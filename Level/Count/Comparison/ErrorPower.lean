module

public import Level.Count.Comparison.ErrorBands
public import Level.Five.HeadClip
public import Level.Five.ParentPair

/-!
# Uniform power-law bands after the short counts

The integral bound on the inverse fifth power uses each retained count
at its own residual conductor. A common threshold of 44 bits then pays
for both the discarded heads and the collision estimate.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

def UnmarkedPower : Prop :=
  ∀ s : ℕ, 700 ≤ s → ∀ x : ResidueGroup s, IsUnit x →
    ‖refLawDft s x‖ ^ 2 ≤ 2.5 / (s : ℝ) ^ 5

private noncomputable def costAt (m d : ℕ) : ℝ :=
  √(2.5 / ((m + 1 - d : ℕ) : ℝ) ^ 5)

private theorem cost_sum {L R m c : ℕ} {C : ℝ} (hl : L ≤ R) (hr : R < m)
    (hb : 1 + ((c : ℝ) + 0.585) / 0.376 ≤ C * 1.6) :
    (1 + ((c : ℝ) + 0.585) / 0.376) * (∑ d ∈ Icc L R, costAt m d ^ 2) ≤
      C * (1 / ((m - R : ℕ) : ℝ) ^ 4 - 1 / ((m + 1 - L : ℕ) : ℝ) ^ 4) := by
  have hc (d : ℕ) : costAt m d ^ 2 =
      2.5 / 1000 ^ 5 * (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5 := by
    rw [costAt, Real.sq_sqrt (by positivity), div_pow, ← mul_div_assoc,
      div_mul_cancel₀ _ (by norm_num)]
  have hp : 0 ≤ C * 1.6 := (by positivity : 0 ≤ 1 + ((c : ℝ) + 0.585) / 0.376).trans hb
  calc
    _ ≤ C * 1.6 * (∑ d ∈ Icc L R, costAt m d ^ 2) :=
      mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _)
    _ = C * 1.6 * (2.5 / 1000 ^ 5 * ∑ d ∈ Icc L R, (1000 / ((m + 1 - d : ℕ) : ℝ)) ^ 5) :=
      by simp only [hc, mul_sum]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (head_integral_sum hl hr)
          (by norm_num : (0 : ℝ) ≤ 2.5 / 1000 ^ 5))
        hp).trans_eq ?_
      ring

theorem refHead_loss {q H : ℕ} {V : Finset BWord}
    (hv : V ⊆ allWords H) (hc : ∀ w ∈ V, ones w ≤ q) :
    residueAvg q (fun x => |refDensity q x - refHead q V x|) = bmass (allWords H \ V) := by
  have hV := bPrefixFree_of_length (fun _ hw => mem_allWords.mp (hv hw))
  have hn : ∀ x, 0 ≤ refDensity q x - refHead q V x :=
    fun x => sub_nonneg.mpr (sum_bT_refDensity_le hV hc x)
  simp only [abs_of_nonneg (hn _)]
  rw [residueAvg_sub, residueAvg_refDensity, mass_complement hv]
  exact congrArg (1 - ·) (residueAvg_sum_bT_refDensity V hc)

private theorem error_power_core {L : ℕ}
    (hprim : ∀ s : ℕ, L ≤ s → ∀ x : ResidueGroup s, IsUnit x →
      ‖refLawDft s x‖ ^ 2 ≤ 2.5 / (s : ℝ) ^ 5)
    (hL : 1 ≤ L) {m n q H W c : ℕ} {C : ℝ}
    (hb : 1 + ((c : ℝ) + 0.585) / 0.376 ≤ C * 1.6)
    (hmn : m < n) (hn : n ≤ q) (hH : 0 < H) (hs : 317 * n ≤ 200 * H)
    (hw : 7 * (c + 1) * H ≤ 20 * W ^ 2) (hdepth : L + winHi H W ≤ m)
    (hlo : winLo H W ≤ winHi H W) :
    BandBound m n (refDensity q)
      (C * (1 / ((m - winHi H W : ℕ) : ℝ) ^ 4 -
        1 / ((m + 1 - winLo H W : ℕ) : ℝ) ^ 4)) (2 * (2 / 2 ^ c)) := by
  have hsize : 3 ^ n ≤ 2 ^ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 200, pow_mul]
    calc
      (3 ^ 200) ^ n ≤ (2 ^ 317) ^ n := Nat.pow_le_pow_left (by decide +kernel) _
      _ ≤ 2 ^ (H * 200) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  let V := goodHeads (2 ^ c) H W
  let I := Icc (winLo H W) (winHi H W)
  have hj (w : BWord) (hw : w ∈ V) : ones w ∈ I := mem_Icc.mpr (mem_goodHeads.mp hw).2.2
  have hd (d : ℕ) (hi : d ∈ I) : d + L ≤ m := by
    have := (mem_Icc.mp hi).2
    omega
  have hc (d : ℕ) (hi : d ∈ I) : d ≤ m := by have := hd d hi; omega
  refine BandBound.of_detail hmn.le _ (refHead q V) ?_ ?_
  · refine (ref_head_drift hmn.le hn hsize (goodHeads_subset_safe _ _ _) hj hc (costAt m)
      ?_).trans (cost_sum hlo (by omega) hb)
    intro a hma _ d hdi y hy
    have h := hd d hdi
    unfold costAt
    refine Real.le_sqrt_of_sq_le ((hprim _ (by omega : L ≤ a - d) y hy).trans ?_)
    apply div_le_div_of_nonneg_left (by norm_num)
    · exact pow_pos (Nat.cast_pos.mpr (by omega)) _
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (by omega)) _
  · rw [refHead_loss (goodHeads_subset _ _ _) (fun w h => (hc _ (hj _ h)).trans (hmn.le.trans hn))]
    exact goodHeads_omitted_dyadic_le hH hw

theorem error_power (hprim : UnmarkedPower) {m n q H W : ℕ}
    (hmn : m < n) (hn : n ≤ q) (hH : 0 < H) (hs : 317 * n ≤ 200 * H)
    (hw : 16 * H ≤ W ^ 2) (hdepth : 700 + winHi H W ≤ m)
    (hlo : winLo H W ≤ winHi H W) :
    BandBound m n (refDensity q)
      (75 * (1 / ((m - winHi H W : ℕ) : ℝ) ^ 4 -
        1 / ((m + 1 - winLo H W : ℕ) : ℝ) ^ 4)) (2 * (2 / 2 ^ 44)) := by
  exact error_power_core (L := 700) hprim (by omega) (by norm_num) hmn hn hH hs (by omega) hdepth hlo

theorem error_power_short (hprim : UnmarkedPower) {m n q H W : ℕ}
    (hmn : m < n) (hn : n ≤ q) (hH : 0 < H) (hs : 317 * n ≤ 200 * H)
    (hw : 7 * (29 + 1) * H ≤ 20 * W ^ 2) (hdepth : 700 + winHi H W ≤ m)
    (hlo : winLo H W ≤ winHi H W) :
    BandBound m n (refDensity q)
      (51 * (1 / ((m - winHi H W : ℕ) : ℝ) ^ 4 -
        1 / ((m + 1 - winLo H W : ℕ) : ℝ) ^ 4)) (2 * (2 / 2 ^ 29)) := by
  exact error_power_core (L := 700) hprim (by omega) (by norm_num) hmn hn hH hs hw hdepth hlo

theorem error_power_small
    (hprim : ∀ s : ℕ, 435 ≤ s → ∀ x : ResidueGroup s, IsUnit x →
      ‖refLawDft s x‖ ^ 2 ≤ 2.5 / (s : ℝ) ^ 5) {m n q H W : ℕ}
    (hmn : m < n) (hn : n ≤ q) (hH : 0 < H) (hs : 317 * n ≤ 200 * H)
    (hw : 7 * (29 + 1) * H ≤ 20 * W ^ 2) (hdepth : 435 + winHi H W ≤ m)
    (hlo : winLo H W ≤ winHi H W) :
    BandBound m n (refDensity q)
      (50 * (1 / ((m - winHi H W : ℕ) : ℝ) ^ 4 -
        1 / ((m + 1 - winLo H W : ℕ) : ℝ) ^ 4)) (2 * (2 / 2 ^ 29)) := by
  exact error_power_core hprim (by omega) (by norm_num) hmn hn hH hs hw hdepth hlo

end CollatzLocal.Narrow
end
