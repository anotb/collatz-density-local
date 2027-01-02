module
public import TritCubePath

/-! A low-to-high choice can use the lower digits and the current trit class. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path

abbrev Buyer := ℕ → ℕ → Bool → ℕ → ℝ

def Honest (f : Buyer) : Prop := ∀ i p b x, 0 ≤ f i p b x ∧ f i p b x ≤ 1

def digit (r i : ℕ) : Bool := decide (r / 2^i % 2 = 1)

def factor (f : Buyer) (i r : ℕ) (e : Bool) (v : ℕ) : ℝ :=
  let a := f i (r % 2^i) ((digit r i) ^^ e) (v%81)
  if e then a else 1-a

def bill (f : Buyer) (r x : ℕ) : List Bool → ℝ
  | [] => 1
  | e::w => factor f w.length r e (move x e) * bill f r (move x e) w

theorem factor_nn {f : Buyer} (h : Honest f) (i r : ℕ) (e : Bool) (v : ℕ) :
    0 ≤ factor f i r e v := by
  unfold factor
  dsimp
  split
  · exact (h _ _ _ _).1
  · exact sub_nonneg.mpr (h _ _ _ _).2

theorem bill_nn {f : Buyer} (h : Honest f) (r x : ℕ) (w : List Bool) : 0 ≤ bill f r x w := by
  induction w generalizing x with
  | nil => simp [bill]
  | cons e w ih => exact mul_nonneg (factor_nn h _ _ _ _) (ih _)

#print axioms bill_nn
end CollatzLocal.TritCube.Path
end
end
