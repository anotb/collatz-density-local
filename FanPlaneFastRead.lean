module
public meta import Lean.Elab.Term
public meta import Lean.Elab.BuiltinTerm

/-! A proposed plane is a little-endian uint32 file over all unit rows,
with the 729 lanes of each row contiguous. The only generated term is a
closed application tree of natural literals. -/
@[expose] public section
namespace CollatzLocal.TritCube.Path.Fan.Plane.Fast

def leaf (v _i : Nat) := v
def branch (k : Nat) (r l : Nat → Nat) (i : Nat) := if k ≤ i then r i else l i

end CollatzLocal.TritCube.Path.Fan.Plane.Fast
end

public meta section
open Lean Elab Term
namespace CollatzLocal.TritCube.Path.Fan.Plane.FastInput

private def chunk (v : ByteArray) (a n : Nat) : Nat → Nat
  | 0 => Id.run do
    let mut x := 0
    for j in [0:n] do
      let k := a + 4*j
      let lo := v[k]!.toNat + 256*v[k+1]!.toNat
      let hi := v[k+2]!.toNat + 256*v[k+3]!.toNat
      x := x + ((lo + 65536*hi) <<< (64*j))
    return x
  | i+1 =>
    let l := n/2
    chunk v a l i + (chunk v (a+4*l) (n-l) i <<< (64*l))

private def single (v : ByteArray) (r : Nat) : Expr :=
  if r%3=0 then mkRawNatLit 0 else
    mkRawNatLit (chunk v ((2*r/3)*729*4) 729 5)

private def fast (v : ByteArray) (a n : Nat) : Nat → Expr
  | 0 => mkApp (mkConst ``Fast.leaf) (single v a)
  | h+1 =>
    if n ≤ 1 then mkApp (mkConst ``Fast.leaf) (single v a) else
    let k := n/2
    mkApp3 (mkConst ``Fast.branch) (mkRawNatLit (a+k))
      (fast v (a+k) (n-k) h) (fast v a k h)

elab "fastPlane% " s:str : term => do
  let v ← IO.FS.readBinFile (((System.FilePath.mk (← Lean.getFileName)).parent.getD ".") / ".lake" / "build" / "tables" / "Plane" / ((System.FilePath.mk s.getString).fileName.getD ""))
  let n := v.size / (486 * 4)
  unless (n == 729 || n == 2187 || n == 6561) && v.size == n * 486 * 4 do
    throwError "incomplete potential"
  return fast v 0 n 13

end CollatzLocal.TritCube.Path.Fan.Plane.FastInput
end

@[expose] public section
theorem CollatzLocal.TritCube.Path.Fan.Plane.FastInput.compare :
    (Nat.ble 6560 6560) = true := by decide +kernel
#print axioms CollatzLocal.TritCube.Path.Fan.Plane.FastInput.compare
end
