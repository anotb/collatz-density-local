module
public import D37NoiseBands

/-! Early counts. Rounding the 131-bit cap down to an integer gives
41 available sites, including for the excluded tail of the real offset. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768
set_option exponentiation.threshold 5000

def slots (j : ℕ) : ℕ := if 39 ≤ j then 41 else mask j
def digits (k i : ℕ) : ℕ := if i ≤ k then slots (k-i) else 0
def price (k : ℕ) : ℕ := 41*2^473 + ∑ v ∈ allWords 485, digits k (ones v)

theorem cutset_41 (ξ : ℝ) (k : ℕ) (v : BWord) : (cutset ξ k v).card ≤ 41 := by
  by_contra! h
  have hc : (42:ℝ) ≤ (cutset ξ k v).card := by exact_mod_cast Nat.succ_le_of_lt h
  have ht := (mul_le_mul_of_nonneg_left hc
    (show 0 ≤ unit131 by unfold unit131 scale; positivity)).trans (cutset_bound ξ k v)
  norm_num [cap131,unit131,scale] at ht

theorem cutoff {k : ℕ} (hk : 39 ≤ k) {v : BWord} (hv : v.length ≤ 485) :
    ((cutset center k v).card:ℝ) ≤
      41*nativeOver 8192 v + (digits k (ones v):ℝ) := by
  have hc : ((cutset center k v).card:ℝ) ≤ 41 := by exact_mod_cast cutset_41 center k v
  rw [nativeOver]
  split
  · rw [mul_one]
    exact hc.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  next h =>
    rw [mul_zero,zero_add,digits]
    split
    next hi =>
      rw [slots]
      split
      · simpa only [Nat.cast_ofNat] using hc
      next hj =>
        have hu := Peel.complete.sufficient (k-ones v) (by omega) v hv (by omega) (le_of_not_gt h)
        rw [Nat.sub_add_cancel hi] at hu
        exact Nat.cast_le.mpr hu
    next hi =>
      have he : cutset center k v = ∅ := by
        apply eq_empty_of_forall_notMem
        intro u hu
        have h0 := (mem_filter.mp hu).2.1
        omega
      rw [he,card_empty]

theorem price_upper {d : Datum} (he : d.origin = center) (hh : d.h = 616)
    {k : ℕ} (hk : 39 ≤ k) : d.cell k ≤ unit131 * price k / 2^485 := by
  have hc := cutset_total d (by omega) k
  rw [he,hh,show (616:ℕ)-131 = 485 by decide] at hc
  have h0 : ((d.H k).card:ℝ) ≤ ∑ v ∈ allWords 485, ((cutset center k v).card:ℝ) := by
    exact_mod_cast hc
  have h1 : (∑ v ∈ allWords 485, ((cutset center k v).card:ℝ)) ≤ (price k:ℝ) := by
    have ht (v : BWord) (hv : v ∈ allWords 485) := cutoff hk (mem_allWords.mp hv).le
    refine (sum_le_sum ht).trans ?_
    have h := tail8192 485
    rw [nativeAvg,div_le_iff₀ (by positivity)] at h
    rw [sum_add_distrib,← mul_sum,price,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_ofNat]
    exact add_le_add (by linarith only [h]) le_rfl
  rw [Datum.cell,hh,unit131]
  have hp := mul_le_mul_of_nonneg_left (h0.trans h1) Seed.scale_pos.le
  linarith only [hp]

#print axioms cutset_41
#print axioms cutoff
#print axioms price_upper
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation
end
