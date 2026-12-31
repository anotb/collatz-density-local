module
public import D37LadderLimits

/-! Integer tests for a table of lower radii. The scale is common to
all entries and the variance numerators have denominator 100000. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave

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
  let t := f i % 4294967296
  let m := i/28
  let k := i%28
  let d := ((f i) >>> 32) % 4294967296
  let a := ((f i) >>> 64) % 4294967296
  if d = 0 then decide (t^2*(m+9) ≤ (2*k*scale)^2) else
  decide (0<t ∧ 0<a ∧ 10*a^2 ≤ scale^2) &&
    if (f i) >>> 96 = 3 then
      decide (3 ≤ m ∧ 3 ≤ k ∧ 3*d*a ≤ 2*scale^2 ∧ price 60000 t d a ∧
        ready f (m-3) k d a)
    else
      decide (4 ≤ m ∧ 4 ≤ k ∧ 4*a < d ∧ 100*d*a ≤ 39*scale^2 ∧
        price 68075 t d a ∧ ready f (m-4) k d a ∧ fit f (m-4) k d a 4)

#print axioms test
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Wave
end
