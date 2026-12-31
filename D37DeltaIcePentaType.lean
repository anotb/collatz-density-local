module
public import D37DeltaQuadOpt

/-! The directed mask on the five low bits. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Finset Gauss

def delta (i j : ℕ) := (j+32-i)%32
def cost (r : ℕ) :=
  if r = 0 then 0 else
  if r = 1 ∨ r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16 then 1 else
  if r = 13 ∨ r = 14 ∨ r = 17 ∨ r = 18 ∨ r = 20 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 28 then 2 else
  if r = 5 ∨ r = 6 ∨ r = 11 ∨ r = 15 ∨ r = 19 then 4 else
  if r = 3 then 5 else 3

def c (i j : Fin 32) := cost (delta i.val j.val)
def pop (U : Fin 32 → ℕ) (k : ℕ) := #{i | U i = k}

def Compare (v : ℝ) : Prop :=
  ∀ {a d s : ℝ}, 0 < a → 5*a < d → d*a ≤ 26/100 →
    0 < s → s^2 ≤ 1-v*a^2 →
    ∀ p q : ℕ → ℝ, (∀ i < 32, p i ∈ Set.Icc (0 : ℝ) 1) → (∀ i < 32, 0 ≤ q i) →
      (∀ i < 32, ∀ j < 32, shift (d-(cost (delta i j) : ℝ)*a) (p i) ≤ q j) →
      shift (s*d) ((∑ i ∈ range 32, p i)/32) ≤ (∑ j ∈ range 32, q j)/32

#print axioms Compare
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
