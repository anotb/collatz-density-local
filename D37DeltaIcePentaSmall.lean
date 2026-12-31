module
public import D37DeltaIcePentaType

/-! Use a common bound on the product of shift and digit cost. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Finset Gauss

def Small (v : ℝ) : Prop :=
  ∀ {a d s : ℝ}, 0 < a → 5*a < d → d*a ≤ 22/100 →
    0 < s → s^2 ≤ 1-v*a^2 →
    ∀ p q : ℕ → ℝ, (∀ i < 32, p i ∈ Set.Icc (0 : ℝ) 1) → (∀ i < 32, 0 ≤ q i) →
      (∀ i < 32, ∀ j < 32, shift (d-(cost (delta i j) : ℝ)*a) (p i) ≤ q j) →
      shift (s*d) ((∑ i ∈ range 32, p i)/32) ≤ (∑ j ∈ range 32, q j)/32

#print axioms Small
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
