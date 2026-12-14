module

public import Level.Count.Comparison.LateGridShape

/-!
# Summing the comparison errors

After grouping by duration, the linear terms use the raw mass once.
The constant terms use at most one charge per integer in the window.
The resulting reciprocal bound telescopes along the late dates.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five

variable {j : ℕ} {W : Finset BWord}

private theorem duration_count (hw : ∀ u ∈ W, LateShape j u) :
    ((W.image List.length).card : ℝ) ≤ 0.016 * lateD j := by
  have hs : W.image List.length ⊆ Icc (2 * lateD j - lateR j) (2 * lateD j + lateR j) := by
    intro s hs
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr (hw u hu).lo, (hw u hu).hi⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc] at hc
  have hx : 1000 * (W.image List.length).card ≤ 16 * lateD j := by
    have h := lateR_width j
    omega
  have hx' : 1000 * ((W.image List.length).card : ℝ) ≤ 16 * lateD j := by exact_mod_cast hx
  linarith only [hx']

theorem late_bill {j t : ℕ} {W : Finset BWord} {f : BWord → ℝ}
    (hw : ∀ u ∈ W, LateShape j u)
    (hm : 3 * 2 ^ 65 * ∑ u ∈ W, rawTerm t u ≤ 101)
    (hp : ∀ T ∈ W.image List.length,
      3 * 2 ^ 65 * (∑ u ∈ W.filter (fun u => u.length = T), f u) ≤
        32 / (lateD j : ℝ) *
          (3 * 2 ^ 65 * ∑ u ∈ W.filter (fun u => u.length = T), rawTerm t u) +
          254000 / (lateD j : ℝ) ^ 2) :
    3 * 2 ^ 65 * (∑ u ∈ W, f u) ≤ 7500 / (lateD j : ℝ) := by
  have hd' : 0 < lateD j := (by decide : 0 < 200000000).trans_le (lateD_min j)
  have hd : 0 < (lateD j : ℝ) := Nat.cast_pos.mpr hd'
  have grouped (g : BWord → ℝ) :
      (∑ T ∈ W.image List.length, ∑ u ∈ W.filter (fun u => u.length = T), g u) =
        ∑ u ∈ W, g u :=
    sum_fiberwise_of_maps_to (g := List.length) (fun _ h => mem_image_of_mem _ h) g
  have hs := sum_le_sum hp
  rw [← mul_sum, grouped f, sum_add_distrib, ← mul_sum, ← mul_sum,
    grouped (rawTerm t), sum_const, nsmul_eq_mul] at hs
  refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_right (duration_count hw) (by positivity))).trans ?_)
  calc
    _ = 7296 / (lateD j : ℝ) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) hd.le

theorem late_charge (j : ℕ) :
    157500 / (lateD (j + 1) : ℝ) + 7500 / (lateD j : ℝ) ≤
      157500 / (lateD j : ℝ) := by
  have hd : (200000000 : ℝ) ≤ lateD j := by exact_mod_cast lateD_min j
  have he : (200000000 : ℝ) ≤ lateD (j + 1) := by exact_mod_cast lateD_min (j + 1)
  have hp : 0 < (lateD j : ℝ) := by linarith only [hd]
  have hq : 0 < (lateD (j + 1) : ℝ) := by linarith only [he]
  have hl : 105 * (lateD j : ℝ) ≤ 100 * lateD (j + 1) := by exact_mod_cast lateD_lower j
  field_simp
  linarith only [hl]

theorem late_charge_le (j : ℕ) : 157500 / (lateD j : ℝ) ≤ 0.0008 := by
  have hd : (200000000 : ℝ) ≤ lateD j := by exact_mod_cast lateD_min j
  refine (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd).trans ?_
  norm_num

end CollatzLocal.Narrow
end
