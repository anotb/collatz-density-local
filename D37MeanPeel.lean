module
public import D37SeedWord

/-! Reconstruction from a descending list of offsets in one odd progression. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Intake
open Peel

def K : Nat := 3^37

structure Tape where
  n : Nat
  a : Nat
  q : Nat

def leVec (m x y : Nat) : Bool := ((m+y-x) &&& m) == m

def strip (r m : Nat) : Nat → Nat → Bool
  | 0, x => x == 0
  | k+1, x =>
    let d := 3^k * (x &&& (m-x))
    leVec m r x && leVec m d x && strip r m k (x-d)

def accepts (t : Nat) (D : Tape) : Bool :=
  let r := rep D.n
  let m := H*r
  let x := D.a*r + (2*K)*D.q
  decide (D.a < 2^138) && decide (D.a % 2 = 1) &&
    decide (D.a % K = (231286882018804460 * 2^t) % K) &&
    ((D.q &&& (4095*r)) == D.q) &&
    leVec m ((D.q >>> 196)+r) D.q &&
    leVec m x ((3*2^(t-2))*r) && strip r m 37 x

theorem component : 3^36 * (3*2^136) < H := by decide +kernel

#print axioms component
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Intake
end
