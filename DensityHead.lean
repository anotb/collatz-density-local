module

public import Level.Five.GateNarrowErrorPackReal
public import Level.Five.GateNarrowErrorPower
public import Level.Five.GateNarrowErrorResidual
public import Level.Five.GateNarrowRelaxEnergy
public import Level.Five.PrefixMarkLaw

/-!
# Estimates on heads before and after the short bands

Below the first count window a retained head may have at least as
many ones as the conductor. The transform then costs at most one.
At the other counts we use the verified mixed primitive profile.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Density

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Relax.Paid

variable {m n q H d a W : ℕ}

private theorem after_bound (hp : Relax.Profile) (hm : m < a) (hq : a ≤ q)
    {ξ : ResidueGroup a} (hξ : IsUnit ξ) (d : ℕ) :
    ‖afterHead q H (fun i => refDensity (q - i))
      (3 ^ (q-a) * (ξ.val : ResidueGroup q)) d‖ ≤ rate (m + 1 - d) := by
  by_cases hd : d ≤ m
  · exact ref_after_bound (by omega) hq (by omega) hξ
      (rate_upper hp (by omega : m + 1 - d ≤ a - d))
  rw [Nat.sub_eq_zero_of_le (by omega : m + 1 ≤ d), afterHead, lawFT_ref, ← Marked.dft_one]
  have he : rate 0 = 1 := by
    rw [rate, show rateSq 0 = 2^128 from rfl]
    norm_num
  rw [he]
  exact Marked.Bounded.norm_dft_le_one (fun _ => by simp) _ _

noncomputable def kept (q H : ℕ) := refHead q (safeHeads (2^36) H)

theorem short_energy (hp : Relax.Profile) (hmn : m ≤ n) (hn : n ≤ q)
    (hH : H ≤ 10000) (hq : H ≤ q) :
    residueAvg q (fun y => detail m n (kept q H) y ^ 2) ≤
      (energy 36 H m n 0 H / (2 : ℝ)^60)^2 := by
  let V := safeHeads ((2 : ℝ)^36) H
  let J := Icc 0 H
  have hV : V ⊆ allWords H := fun _ hw => mem_allWords.mpr (mem_safeHeads.mp hw).1
  have hj : ∀ w ∈ V, ones w ∈ J :=
    fun w hw => mem_Icc.mpr ⟨Nat.zero_le _, (ones_le_length w).trans_eq (mem_safeHeads.mp hw).1⟩
  have hQ : ∀ d ∈ J, d ≤ q := fun _ hd => (mem_Icc.mp hd).2.trans hq
  have he : residueAvg q (fun y => detail m n (kept q H) y ^ 2) ≤
      (∑ d ∈ J, rate (m + 1 - d) * √(countMoment n H V d))^2 := by
    refine error_triangle hmn hn _ J (headDensity n H V) (fun d => rate (m + 1 - d))
      (countMoment n H V) (fun _ _ => rate_nonneg _) (fun d _ => headEnergy_exact hV d) ?_
    intro a hma han ξ hξ
    change ‖lawFT (refHead q V) _‖ ≤ _
    rw [refHead, headLaw_group hV hj hQ _ (han.trans hn) ξ]
    refine (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)
    have hhd := headDensity_fxDft_lift han (le_refl n) H V d ξ
    simp only [residueReduction_self] at hhd
    rw [norm_mul, mul_comm, errorAmp, hhd]
    exact mul_le_mul_of_nonneg_right (after_bound hp hma (han.trans hn) hξ d) (norm_nonneg _)
  refine he.trans (pow_le_pow_left₀
    (sum_nonneg fun _ _ => mul_nonneg (rate_nonneg _) (Real.sqrt_nonneg _))
    (le_trans ?_ (energy_bound _ _ _ _ _ _)) 2)
  exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (Pack.moment_le (by decide : 0 < 36) hH (mem_Icc.mp hd).2
      (Subset.rfl : V ⊆ safeHeads (2^36) H) n)) (rate_nonneg _)

def wideCost (m H W : ℕ) := 163 * (winHi H W + 1 - winLo H W) * rateSq (m + 1 - winHi H W)

theorem wide_band (hp : Relax.Profile) (hmn : m ≤ n) (hn : n ≤ q)
    (hH : 0 < H) (hs : 317*n ≤ 200*H) (hw : 7 * (60 + 1) * H ≤ 20 * W^2)
    (hc : winHi H W ≤ m) :
    BandBound m n (refDensity q) (wideCost m H W / (2 : ℝ)^128) (2 * (2 / 2^60)) := by
  have hsize : 3 ^ n ≤ 2 ^ H := by
    apply (Nat.pow_le_pow_iff_left (by decide : (200 : ℕ) ≠ 0)).mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n 200, pow_mul]
    calc
      (3 ^ 200) ^ n ≤ (2 ^ 317) ^ n := Nat.pow_le_pow_left (by decide +kernel) _
      _ ≤ 2 ^ (H * 200) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  let V := goodHeads ((2 : ℝ)^60) H W
  let I := Icc (winLo H W) (winHi H W)
  have hj (w : BWord) (hw : w ∈ V) : ones w ∈ I := mem_Icc.mpr (mem_goodHeads.mp hw).2.2
  have hd (d : ℕ) (h : d ∈ I) : d ≤ m := (mem_Icc.mp h).2.trans hc
  refine BandBound.of_detail hmn _ (refHead q V) ?_ ?_
  · refine (ref_head_drift hmn hn hsize (goodHeads_subset_safe _ _ _) hj hd
      (fun _ => rate (m + 1 - winHi H W)) ?_).trans ?_
    · intro a hma _ d hdi y hy
      have := (mem_Icc.mp hdi).2
      exact rate_upper hp (by omega) y hy
    rw [sum_const, nsmul_eq_mul, rate, Real.sq_sqrt (by positivity)]
    unfold I wideCost
    rw [Nat.card_Icc, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc,
      mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · rw [refHead_loss (goodHeads_subset _ _ _) (fun w h => (hd _ (hj _ h)).trans (hmn.trans hn))]
    exact goodHeads_omitted_dyadic_le hH hw

#print axioms short_energy
#print axioms wide_band

end CollatzLocal.Narrow.Fourth.Density
end

