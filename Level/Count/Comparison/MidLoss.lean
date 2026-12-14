module

public import Level.Count.Comparison.LateSpacing
public import Level.FixedTime.Terminal

/-!
# Cost of large overshoots and continuation densities

At a fixed parent time use the same family of first-passage prefixes.
The fair cost of the large jumps is at most 2⁻⁶⁴. The remaining error
is bounded by the second moment of the continuation times 2⁻¹¹⁰.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Mid

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {t q D : ℕ} {ℓ : ℝ} {W U : Finset BWord}

noncomputable def fee (ℓ : ℝ) (q : ℕ) (w : BWord) (y : ResidueGroup (q - ones w)) : ℝ :=
  if 64 < ovs w ℓ then refDensity (q - ones w) y
  else refDensity (q - ones w) y ^ 2 / 2 ^ 110

noncomputable def tax (ℓ : ℝ) (q : ℕ) (W : Finset BWord) (x : ResidueGroup q) : ℝ :=
  ∑ w ∈ W, bT q (q - ones w) w (fee ℓ q w) x

theorem tax_nonneg (ℓ : ℝ) (q : ℕ) (W : Finset BWord) (x : ResidueGroup q) :
    0 ≤ tax ℓ q W x := by
  refine sum_nonneg fun w _ => bT_nonneg ?_ x
  intro y
  change 0 ≤ fee ℓ q w y
  unfold fee
  split
  · exact refDensity_nonneg _ _
  positivity

private theorem mean_fee (hE : ∀ m ≤ q, residueAvg m (fun y => refDensity m y ^ 2) ≤ 2 ^ 66)
    (w : BWord) (hw : ones w ≤ q) :
    residueAvg q (bT q (q - ones w) w (fee ℓ q w)) ≤
      (if 64 < ovs w ℓ then ((2 : ℝ) ^ w.length)⁻¹ else 0) +
      ((2 : ℝ) ^ w.length)⁻¹ * (1 / 2 ^ 44) := by
  rw [residueAvg_bT (by omega)]
  unfold fee
  by_cases h : 64 < ovs w ℓ
  · simp only [ite_eq_left h, residueAvg_refDensity, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  simp only [ite_eq_right h, zero_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : residueAvg (q - ones w)
      (fun y => refDensity (q - ones w) y ^ 2 / 2 ^ 110) =
      residueAvg (q - ones w) (fun y => refDensity (q - ones w) y ^ 2) / 2 ^ 110 := by
    rw [residueAvg_def, residueAvg_def, ← sum_div, mul_div_assoc]
  rw [he]
  linarith only [hE (q - ones w) (Nat.sub_le _ _)]

open Classical in
theorem mean_tax (hE : ∀ m ≤ q, residueAvg m (fun y => refDensity m y ^ 2) ≤ 2 ^ 66)
    (hl : 0 < ℓ) (hw : ∀ w ∈ W, IsFP ℓ w ∧ ones w ≤ q) :
    residueAvg q (tax ℓ q W) ≤ 1 / 2 ^ 64 + 1 / 2 ^ 44 := by
  have hu : bmass (W.filter fun w => 64 < ovs w ℓ) ≤ 1 / 2 ^ 64 := by
    have hm := bmass_FP_overshoot_le hl (W.sup List.length) 64
    rw [zpow_neg, zpow_natCast, ← one_div] at hm
    refine le_trans ?_ hm
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro w h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_wordsUpTo.mpr (le_sup h), (hw _ h).1, by simpa using h'⟩
  have hp := bmass_le_one (bPrefixFree_of_isFP fun w hw' => (hw w hw').1)
  unfold tax
  rw [residueAvg_sum W (fun w => bT q (q - ones w) w (fee ℓ q w))]
  refine (sum_le_sum (fun w hw' => mean_fee (ℓ := ℓ) hE w (hw w hw').2)).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_mul]
  exact add_le_add hu ((mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ 1/2^44)).trans_eq
    (one_mul _))

theorem slice_tax (hE : ∀ m ≤ q, residueAvg m (fun y => refDensity m y ^ 2) ≤ 2 ^ 66)
    (hl : 0 < ℓ) (hw : ∀ w ∈ W, IsFP ℓ w ∧ ones w ≤ q)
    (hs : Spaced q (1 / (3 * 2 ^ 65)) t U) :
    (3 * 2 ^ 65) * weigh t U (tax ℓ q W) ≤ 1 / 2 ^ 64 + 1 / 2 ^ 44 := by
  have hh := hs (tax ℓ q W)
  simp only [abs_of_nonneg (tax_nonneg _ _ _ _)] at hh
  linarith only [hh, mean_tax hE hl hw]

end CollatzLocal.Narrow.Mid
end
