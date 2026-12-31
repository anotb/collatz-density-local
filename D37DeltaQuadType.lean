module
public import D37ClipTypes

/-! The directed mask on the four low bits. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
open Finset Gauss

def delta (i j : ℕ) := (j+16-i)%16
def cost (r : ℕ) :=
  if r = 0 then 0 else
  if r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 then 1 else
  if r = 3 then 4 else if r = 5 ∨ r = 6 ∨ r = 11 ∨ r = 15 then 3 else 2

def c (i j : Fin 16) := cost (delta i.val j.val)
def pop (U : Fin 16 → ℕ) (k : ℕ) := #{i | U i = k}

def Shapes (n₀ n₁ n₂ n₃ : ℕ) : Prop :=
  0 < n₀ ∧ n₀+n₁+n₂+n₃ = 16 ∧
    ((n₃ = 0 ∧ (n₂ = 0 ∨ n₀*n₂ ≤ n₁^2)) ∨
     (0 < n₃ ∧ n₀ ≤ 2 ∧ n₃ ≤ 2 ∧ n₀+n₃ ≤ 3 ∧ 2*n₀+2 ≤ n₁ ∧ 2*n₃+2 ≤ n₂))

def Histogram (U : Fin 16 → ℕ) : Prop :=
  (∀ i, U i ≤ 3) ∧ Shapes (pop U 0) (pop U 1) (pop U 2) (pop U 3)

def Compare (v : ℝ) : Prop :=
  ∀ {a d s : ℝ}, 0 < a → 4*a < d → d*a ≤ 39/100 →
    0 < s → s^2 ≤ 1-v*a^2 →
    ∀ p q : ℕ → ℝ, (∀ i < 16, p i ∈ Set.Icc (0 : ℝ) 1) → (∀ i < 16, 0 ≤ q i) →
      (∀ i < 16, ∀ j < 16, shift (d-(cost (delta i j) : ℝ)*a) (p i) ≤ q j) →
      shift (s*d) ((∑ i ∈ range 16, p i)/16) ≤ (∑ j ∈ range 16, q j)/16

#print axioms Histogram
#print axioms Compare
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
end
end
