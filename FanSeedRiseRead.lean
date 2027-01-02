module
public meta import Lean.Elab.Term
public meta import Lean.Elab.BuiltinTerm

/-! A page file only proposes a piecewise constant function of natural
numbers. The elaboration result consists of tests and numeral literals. -/
public meta section
open Lean Elab Term
namespace CollatzLocal.Frugal.Rise.Read

private def row (v : ByteArray) (a n : Nat) : Nat → Nat
  | 0 => Id.run do
    let mut x := 0
    for j in [0:n] do
      let k := a + 3*j
      let mant := v[k]!.toNat + 256*v[k+1]!.toNat
      let exp := v[k+2]!.toNat
      x := x + (mant <<< (64*j+exp))
    return x
  | i+1 =>
    let l := n/2
    row v a l i + (row v (a+3*l) (n-l) i <<< (64*l))

private def record := 3+3*6561
private def label (v : ByteArray) (a : Nat) : Nat :=
  let i := a*record
  v[i]!.toNat + (v[i+1]!.toNat+256*v[i+2]!.toNat)*256

private def terms (v : ByteArray) (x : Expr) (a n : Nat) : Nat → Expr
  | 0 => mkRawNatLit (row v (a*record+3) 6561 8)
  | h+1 =>
    if n ≤ 1 then mkRawNatLit (row v (a*record+3) 6561 8) else
    let k := n/2
    let b := mkApp2 (mkConst ``Nat.ble) (mkRawNatLit (label v (a+k))) x
    mkApp4 (mkConst ``cond [Level.one]) (mkConst ``Nat) b
      (terms v x (a+k) (n-k) h) (terms v x a k h)

elab "seed17% " s:str : term => do
  let v ← IO.FS.readBinFile (((System.FilePath.mk (← Lean.getFileName)).parent.getD ".") / ".lake" / "build" / "tables" / "SeedRise" / "pages" / s.getString)
  let n := v.size / record
  unless 0 < n && n * record == v.size do throwError "incomplete page"
  return mkLambda `i BinderInfo.default (mkConst ``Nat)
    (terms v (mkBVar 0) 0 n (Nat.log2 n+1))

end CollatzLocal.Frugal.Rise.Read
end

@[expose] public section
theorem CollatzLocal.Frugal.Rise.Read.bool_le : (Nat.ble 4 7) = true := by decide +kernel
#print axioms CollatzLocal.Frugal.Rise.Read.bool_le
end
