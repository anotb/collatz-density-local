module
public import D37Wire29

/-! The three low binary positions. The index is normalized by the
first available odd coefficient, so the cost table has fixed orientation. -/

@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
open Finset Gauss

def delta (i j : ℕ) := (j+8-i)%8

def small (r : ℕ) : ℕ :=
  if r = 0 then 0 else if r = 1 ∨ r = 2 ∨ r = 4 then 1 else 2

def cost (r : ℕ) : ℕ := if r = 3 then 3 else small r

def Var (v : ℝ) : Prop :=
  ∀ {a s : ℝ}, 0 < a → a^2 ≤ 1/10 → 0 < s → s^2 ≤ 1-v*a^2 →
    ∀ z : ℕ → ℝ, (∀ i < 8, ∀ j < 8, z i-z j ≤ (small (delta i j) : ℝ)*a) →
      Gauss.VarianceBound (range 8) z s

def Compare (v : ℝ) : Prop :=
  ∀ {a d s : ℝ}, 0 < a → a^2 ≤ 1/10 → 0 ≤ d → d*a ≤ 2/3 →
    0 < s → s^2 ≤ 1-v*a^2 →
    ∀ p q : ℕ → ℝ, (∀ i < 8, p i ∈ Set.Icc (0 : ℝ) 1) → (∀ i < 8, 0 ≤ q i) →
      (∀ i < 8, ∀ j < 8, shift (d-(cost (delta i j) : ℝ)*a) (p i) ≤ q j) →
      shift (s*d) ((∑ i ∈ range 8, p i)/8) ≤ (∑ j ∈ range 8, q j)/8

#print axioms Compare
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
