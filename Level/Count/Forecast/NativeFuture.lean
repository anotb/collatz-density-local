module

public import Level.Count.Forecast.NativeTail
public import Level.Count.Forecast.NativeClockDefs

/-!
# The joint head event

The suffix test uses the same bits for its offset and count. At the
terminal cut the only deletion needed is the uniform offset tail.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens.Level.FixedTime

noncomputable def nativePay (i : ℕ) : ℝ :=
  if i ∈ Icc 434 519 then nativeSurvival i else 0

theorem nativePay_bounds
    (hs : ∀ i ≤ 519, 0 ≤ nativeSurvival i ∧ nativeSurvival i ≤ 1) (i : ℕ) : 0 ≤ nativePay i ∧ nativePay i ≤ 1 := by
  unfold nativePay
  split
  · next h => exact hs i (mem_Icc.mp h).2
  · exact ⟨le_rfl, zero_le_one⟩

theorem nativePay_avg {j : ℕ} (hj : j ≤ 400) (t : ℕ) :
    nativeAvg (1028-t) (fun w => nativePay (j + ones w)) = nativeJoint j t := by
  have he (w : BWord) : nativePay (j + ones w) =
      ∑ i ∈ Icc 434 519, if j + ones w = i then nativeSurvival i else 0 := by
    rw [nativePay, sum_ite_eq]
  rw [nativeAvg]
  simp only [he]
  rw [sum_comm, sum_div, nativeJoint]
  refine sum_congr rfl fun i hi => ?_
  have hu := mem_Icc.mp hi
  have he' (w : BWord) : j + ones w = i ↔ ones w = i - j := by omega
  simp only [he', ← sum_filter, sum_const, nsmul_eq_mul, Binary.bin_card]
  ring

noncomputable def nativeEvent (j : ℕ) (a b : ℝ) (w : BWord) : ℝ :=
  if a < (boff w : ℝ) ∧ (boff w : ℝ) ≤ b then nativePay (j + ones w) else 0

noncomputable def nativeFuture (n j : ℕ) (a b : ℝ) : ℝ :=
  nativeAvg n (nativeEvent j a b)

theorem nativeFuture_nonneg
    (hs : ∀ i ≤ 519, 0 ≤ nativeSurvival i ∧ nativeSurvival i ≤ 1) (n j : ℕ) (a b : ℝ) : 0 ≤ nativeFuture n j a b := by
  rw [nativeFuture, nativeAvg]
  refine div_nonneg (sum_nonneg fun w _ => ?_) (by positivity)
  unfold nativeEvent
  split
  · exact (nativePay_bounds hs _).1
  · exact le_rfl

theorem nativeFuture_step (n j : ℕ) (a b : ℝ) :
    nativeFuture (n+1) j a b =
      (nativeFuture n j (2*a) (2*b) + nativeFuture n (j+1) ((2*a-1)/3) ((2*b-1)/3)) / 2 := by
  have h0 : (fun w => nativeEvent j a b (false :: w)) = nativeEvent j (2*a) (2*b) := by
    funext w
    have he : ones (false :: w) = ones w := by simp [ones]
    have hc : (boff (false :: w) : ℝ) = (boff w : ℝ)/2 := by norm_num [boff] <;> ring
    have hr : (a < (boff w : ℝ)/2 ∧ (boff w : ℝ)/2 ≤ b) ↔
        2*a < (boff w : ℝ) ∧ (boff w : ℝ) ≤ 2*b := by constructor <;> intro h <;> constructor <;> linarith
    simp only [nativeEvent, he, hc, hr]
  have h1 : (fun w => nativeEvent j a b (true :: w)) =
      nativeEvent (j+1) ((2*a-1)/3) ((2*b-1)/3) := by
    funext w
    have he : j + ones (true :: w) = j+1 + ones w := by simp [ones] <;> omega
    have hc : (boff (true :: w) : ℝ) = (1 + 3 * (boff w : ℝ))/2 := by norm_num [boff] <;> ring
    have hr : (a < (1+3*(boff w : ℝ))/2 ∧ (1+3*(boff w : ℝ))/2 ≤ b) ↔
        (2*a-1)/3 < (boff w : ℝ) ∧ (boff w : ℝ) ≤ (2*b-1)/3 := by
      constructor <;> intro h <;> constructor <;> linarith
    simp only [nativeEvent, he, hc, hr]
  unfold nativeFuture
  rw [nativeAvg_step, h0, h1]

theorem nativeFuture_terminal
    (hs : ∀ i ≤ 519, 0 ≤ nativeSurvival i ∧ nativeSurvival i ≤ 1)
    {j : ℕ} (hj : j ≤ 400) (t : ℕ) {a b : ℝ}
    (ha : a < 0) (hb : 8192 ≤ b) :
    nativeJoint j t - 1/2000 ≤ nativeFuture (1028-t) j a b := by
  rw [← nativePay_avg hj, nativeFuture]
  refine (sub_le_sub_left (nativeOver_cap (1028-t)) _).trans ?_
  unfold nativeAvg
  rw [← sub_div, ← sum_sub_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun w _ => ?_) (by positivity)
  have h0 := ha.trans_le (Rat.cast_nonneg.mpr (boff_nonneg w))
  have hp := nativePay_bounds hs (j + ones w)
  by_cases h : (boff w : ℝ) ≤ 8192
  · rw [nativeEvent, if_pos ⟨h0,h.trans hb⟩, nativeOver, if_neg (not_lt.mpr h), sub_zero]
  rw [nativeOver, if_pos (lt_of_not_ge h), nativeEvent]
  split <;> linarith only [hp.1,hp.2]

end CollatzLocal.Narrow
end
