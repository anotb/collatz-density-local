module

public import Level.Descent.Crossings.Core

/-! The only positive boundary charge comes from twice the selected landing places. -/

@[expose] public section
namespace CollatzLocal.Line
open Finset CollatzLocal.Descent CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime
variable {a n Y x P k : ℕ} {E : Finset ℕ} {g : ℕ → ℝ}

open Classical in
noncomputable def mask (Y : ℕ) (E : Finset ℕ) (g : ℕ → ℝ) (x : ℕ) : ℝ :=
  if Miss Y E x then g x else 0

theorem mask_test (Y : ℕ) (E : Finset ℕ) (hg : Tested a g) :
    Tested a (mask Y E g) := by
  refine ⟨fun x => ?_, fun x hx => hg.2 x ?_⟩
  · unfold mask
    split
    · exact hg.1 x
    · norm_num
  intro he
  exact hx (by simp [mask, he])

theorem boundary_bound (ha : 0 < a) (hl : 3 * a ≤ Y) (hu : Y ≤ 9 * a) (hn : 1 ≤ n)
    (hd : 3 ^ n ∣ a) (he : E.card * n ^ 8 ≤ Y) (k : ℕ) :
    ∑ x ∈ boundary Y E, Power.weight 1 k n x ≤ 2000 / (n : ℝ) ^ 2 := by
  have hb : boundary Y E ⊆ Ico a (18 * a) := by
    intro x hx
    obtain ⟨l, u⟩ := mem_Ico.mp (mem_inter.mp hx).2
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hc : (boundary Y E).card ≤ E.card :=
    (card_le_card inter_subset_left).trans card_image_le
  have hc' : ((boundary Y E).card : ℝ) * (n : ℝ) ^ 8 ≤ 144 * a := by
    exact_mod_cast (Nat.mul_le_mul_right (n ^ 8) hc).trans (he.trans (by omega : Y ≤ 144 * a))
  calc
    _ ≤ ∑ x ∈ boundary Y E, rho n x / (a : ℝ) := by
      refine sum_le_sum fun x hx => (weight_bound ..).trans ?_
      exact div_le_div_of_nonneg_left (rho_nn ..) (by positivity)
        (Nat.cast_le.mpr (mem_Ico.mp (hb hx)).1)
    _ ≤ _ := by
      rw [← sum_div, div_le_iff₀ (by positivity), mul_comm]
      exact rare_weight hn hd hb hc'

theorem base_flux (hl : 3 * a ≤ Y) (E : Finset ℕ) (k n P : ℕ) :
    observe 1 k n P (mask Y E (cross a)) ≤ ∑ x ∈ boundary Y E, Power.weight 1 k n x := by
  have hs : observe 1 k n P (mask Y E (cross a)) ≤
      ∑ x ∈ (range P).filter (fun x => x ∈ boundary Y E), Power.weight 1 k n x := by
    rw [observe, sum_filter]
    refine sum_le_sum fun x _ => ?_
    by_cases hb : x ∈ boundary Y E
    · rw [ite_eq_left hb]
      exact mul_le_of_le_one_right (weight_nn ..)
        ((le_abs_self _).trans ((mask_test Y E (test_cross a)).1 x))
    rw [ite_eq_right hb]
    refine mul_nonpos_of_nonneg_of_nonpos (weight_nn ..) ?_
    by_cases h : Miss Y E x
    · have ht : Y ≤ tmap x := le_of_not_gt fun hy => hb (h.exit hy)
      rw [mask, ite_eq_left h, cross, Power.step, Power.step, ite_eq_left (hl.trans h.1),
        ite_eq_left (hl.trans ht), sub_self]
    · rw [mask, ite_eq_right h]
  exact hs.trans (sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
    fun _ _ _ => weight_nn ..)

end CollatzLocal.Line
end
