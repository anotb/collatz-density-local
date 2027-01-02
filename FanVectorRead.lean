module
public meta import Lean.Elab.Term
public meta import Lean.Elab.BuiltinTerm

/-! Proposed state values only.  Each proposed function elaborates to
    a binary decision tree over natural literals, as in D37GrantRead. -/
public meta section
open Lean Elab Term
namespace CollatzLocal.TritCube.Path.Fan.Vector.Input

private def row (v : ByteArray) (a n : Nat) : Nat → Nat
  | 0 => Id.run do
    let mut x := 0
    for j in [0:n] do
      let k := a + 5*j
      let lo := v[k]!.toNat + 256*v[k+1]!.toNat
      let hi := v[k+2]!.toNat + 256*v[k+3]!.toNat + 65536*v[k+4]!.toNat
      x := x + ((lo + 65536*hi) <<< (64*j))
    return x
  | i+1 =>
    let l := n/2
    row v a l i + (row v (a+5*l) (n-l) i <<< (64*l))

private def single (v : ByteArray) (r : Nat) : Expr :=
  let pos := if r%3=0 then 162 else 2*r/3
  mkRawNatLit (row v (pos*729*5) 729 5)

private def terms (v : ByteArray) (x : Expr) (a n : Nat) : Nat → Expr
  | 0 => single v a
  | h+1 =>
    if n ≤ 1 then single v a else
    let k := n/2
    let b := mkApp2 (mkConst ``Nat.ble) (mkRawNatLit (a+k)) x
    mkApp4 (mkConst ``cond [Level.one]) (mkConst ``Nat) b
      (terms v x (a+k) (n-k) h) (terms v x a k h)

elab "vectorFan% " s:str : term => do
  let v ← IO.FS.readBinFile (((System.FilePath.mk (← Lean.getFileName)).parent.getD ".") / ".lake" / "build" / "tables" / "FanVector" / s.getString)
  unless v.size == 163*729*5 do throwError "incomplete page"
  return mkLambda `i BinderInfo.default (mkConst ``Nat)
    (terms v (mkBVar 0) 0 243 8)

end CollatzLocal.TritCube.Path.Fan.Vector.Input
end

@[expose] public section
theorem CollatzLocal.TritCube.Path.Fan.Vector.Input.compare :
    (Nat.ble 242 242) = true := by decide +kernel
#print axioms CollatzLocal.TritCube.Path.Fan.Vector.Input.compare
end
