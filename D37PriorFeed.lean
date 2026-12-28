module
public import D37PriorFee
public import D37OpenCore

/-! Coarse prices needed for the W7 leaves. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Prior.Bank

def Feed (good : ℕ → Prop) : Prop :=
  ∀ i < 77, ∃ A : Finset ℕ, 3^(qOf i - 37) * ppm i ≤ 1000000 * A.card ∧
    ∀ z ∈ A, z < 3^(qOf i) ∧ z % 3^37 = Opening.address ∧
      Opening.toll good (qOf i) (wOf i) z

theorem Feed.at_row {good : ℕ → Prop} (h : Feed good) {i : ℕ} (hi : i < 77) :
    ∃ A : Finset ℕ, 3^(qOf i - 37) * ppm i ≤ 1000000 * A.card ∧
      ∀ z ∈ A, z < 3^(qOf i) ∧ z % 3^37 = Opening.address ∧
        Opening.toll good (qOf i) (wOf i) z := h i hi

#print axioms Feed.at_row
end CollatzLocal.Narrow.DensityRoute.Port.Prior.Bank
end
