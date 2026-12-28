module
public import D37PassLiteOrder

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Trim
open Finset _root_.CollatzLocal.Narrow.LiftReplay Bellman
open scoped Pointwise
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

def clock (p j : ℕ) := 60 + 8 * Lite.lag p (Lite.slot p j)
def width (p : ℕ) := Lite.mWidth (Lite.old p) - 36

noncomputable def pile (p n i a : ℕ) (y : ℕ → ℕ) : Finset (RingAt n) :=
  ((Lite.model p).copies (fun j => masks n (Lite.degree p) (clock p j) i a (y j))).sum

def Encoded (p : ℕ) : Prop :=
  ∀ i : ℕ, i=1 ∨ i=2 → ∀ a < 3^(Lite.degree p),
    ∃ y : ℕ → ℕ, (∀ j, y j = 1 ∨ y j = 2) ∧
      ∃ (R : ℕ → ℕ → Prop) (u d : RingAt (Lite.old p)), IsUnit u ∧
        Gauss.Expands (Gauss.shift ((Lite.shift p : ℝ)/512))
          (range (2^(Lite.mWidth (Lite.old p)))) R ∧
        Gauss.Encodes (Lite.mWidth (Lite.old p)) (pile p (Lite.old p) i a y) R u d

def Ordered (p m : ℕ) : ℕ → ℕ → ℕ → List Part → Prop
  | k, t, _, [] => k=(Pass.motion p).length ∧ t=m
  | k, t, v, b::bs =>
    k ≤ b.f.n ∧ b.f.n ≤ (Pass.motion p).length ∧ b.f.v ≤ v ∧
    (b.f.v=10 ∨ b.f.v=9 ∨ b.f.v=8 ∨ b.f.v=5) ∧
    b.e + Pass.gap b.f.v ≤ m ∧ t ≤ b.e ∧
    (∀ j ∈ ((Pass.motion p).take b.f.n).drop k, m+57 ≤ clock p j+t) ∧
    Ordered p m b.f.n b.e b.f.v bs

#print axioms Encoded
#print axioms Ordered

end CollatzLocal.Narrow.DensityRoute.Port.Trim
end
