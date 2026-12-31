module
public import D37LadderLimits

/-! Each row gives the radius numerator, center, step and comparison arity.
The tag 0 means the analytic binary bound and 2 means the full relation. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Grid5

def scale : Nat := 16777216
def price (v t d a : Nat) : Prop :=
  100000*t^2*scale^2 + v*d^2*a^2 ≤ 100000*d^2*scale^2
instance (v t d a : Nat) : Decidable (price v t d a) := by unfold price; infer_instance
def get (f : Nat → Nat) (m k : Nat) : Nat := f (28*m+k) % 4294967296
def fit (f : Nat → Nat) (m k d a j : Nat) : Prop :=
  d ≤ get f m (k-j) + j*a
instance (f : Nat → Nat) (m k d a j : Nat) : Decidable (fit f m k d a j) := by
  unfold fit; infer_instance
def ready (f : Nat → Nat) (m k d a : Nat) :=
  fit f m k d a 0 ∧ fit f m k d a 1 ∧ fit f m k d a 2 ∧ fit f m k d a 3
instance (f : Nat → Nat) (m k d a : Nat) : Decidable (ready f m k d a) := by
  unfold ready; infer_instance
def test (f : Nat → Nat) (i : Nat) : Bool :=
  let z := f i
  let t := z % 4294967296
  let m := i/28
  let k := i%28
  let d := (z >>> 32) % 4294967296
  let a := (z >>> 64) % 4294967296
  let b := z >>> 96
  if b = 0 then decide (t^2*(m+9) ≤ (2*k*scale)^2) else
  if b = 2 then decide (m ≤ k) else
  decide (0<t ∧ 0<a ∧ 0<d) &&
    if b = 1 then
      decide (1 ≤ m ∧ 1 ≤ k ∧ price 25000 t d a ∧
        fit f (m-1) k d a 0 ∧ fit f (m-1) k d a 1)
    else if b = 3 then
      decide (3 ≤ m ∧ 3 ≤ k ∧ 3*d*a ≤ 2*scale^2 ∧ price 60000 t d a ∧
        ready f (m-3) k d a ∧ 10*a^2 ≤ scale^2)
    else if b = 4 then
      decide (4 ≤ m ∧ 4 ≤ k ∧ 4*a < d ∧ 100*d*a ≤ 39*scale^2 ∧
        price 68075 t d a ∧ ready f (m-4) k d a ∧ fit f (m-4) k d a 4)
    else
      decide (5 ≤ m ∧ 5 ≤ k ∧ 5*a < d ∧ 100*d*a ≤ 22*scale^2 ∧
        price 78600 t d a ∧ ready f (m-5) k d a ∧ fit f (m-5) k d a 4 ∧
        fit f (m-5) k d a 5)

#print axioms test
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Grid5
end
