module

public import Level.Descent.Density.Smooth

/-!
# A single absolute-mean estimate over the six adjacent precision intervals

All head laws are filled to the same horizon. Their retained differences have
disjoint conductor supports, so the squared means add before taking the root.
-/

@[expose] public section
namespace CollatzLocal.Descent.Record.Combined

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Five
open CollatzLocal.Five.LateBands

def level (t i : ℕ) : ℕ := 87000 + t + 5000 * i

noncomputable def rate (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2

noncomputable def charge (t i : ℕ) : ℝ := rate (level t (i + 1))

private theorem common_band {m n D : ℕ} (hn : 92000 ≤ n) (hm : m < n)
    (hw : n ≤ m + 5000) (hD : 4 * n ≤ D) :
    BandBound m n (bits D D) ((93000 * rate n) ^ 2) (6 * rate n) := by
  have hd : ∀ d ∈ counts n, d + 1158 ≤ m + 1 := by
    intro d hd
    have := cut_gap hn hw hd
    omega
  have hh := (headLen_le (n := n) (by omega)).trans hD
  have he := (groupMass_extend_energy hm (by omega : n ≤ D) (kept_subset n)
    (kept_count n) hd hh le_rfl).trans (head_cost hn hw)
  refine (band_of_head hm.le (kept_subset n) hh le_rfl (cut_loss hn) he).mono ?_ ?_ <;>
    simp only [rate, ← mul_div_assoc, mul_one] <;> norm_num

private theorem joined (t k : ℕ) (hk : k ≤ 6) :
    BandBound (level t 0) (level t k) (bits (4 * level t 6) (4 * level t 6))
      (∑ i ∈ range k, (93000 * charge t i) ^ 2)
      (∑ i ∈ range k, 6 * charge t i) := by
  induction k with
  | zero => simpa using BandBound.empty (level t 0) (bits (4 * level t 6) (4 * level t 6))
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ]
    refine BandBound.join (by unfold level; omega) (by unfold level; omega)
      (ih (by omega)) ?_
    exact common_band (by unfold level; omega) (by unfold level; omega)
      (by unfold level; omega) (by unfold level; omega)

private theorem decreasing (t : ℕ) : Antitone (charge t) := by
  intro i j h
  exact div_le_div_of_nonneg_left (by norm_num) (by unfold level; positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by unfold level; omega)) 2)

private theorem spread (t i : ℕ) (hi : i ∈ range 6) :
    0.61 * charge t 0 ≤ charge t i := by
  have hi' := mem_range.mp hi
  have h : (level t (i + 1) : ℝ) ≤ 1.28 * level t (0 + 1) := by
    have h' : 100 * level t (i + 1) ≤ 128 * level t (0 + 1) := by
      unfold level
      omega
    have hh : 100 * (level t (i + 1) : ℝ) ≤ 128 * level t (0 + 1) := by exact_mod_cast h'
    linarith
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
  unfold charge rate
  rw [← mul_div_assoc, div_le_div_iff₀ (by unfold level; positivity) (by unfold level; positivity)]
  linarith only [hs, sq_nonneg (level t (0 + 1) : ℝ)]

private theorem six_sq (t : ℕ) :
    (∑ i ∈ range 6, (93000 * charge t i) ^ 2) ≤
      (39153 * ∑ i ∈ range 6, charge t i) ^ 2 := by
  let u := charge t 0
  let s := ∑ i ∈ range 6, charge t i
  have h : ∀ i ∈ range 6, charge t i ^ 2 + 0.61 * u ^ 2 ≤ 1.61 * u * charge t i := by
    intro i hi
    have hg : 0 ≤ (charge t i - 0.61 * u) * (u - charge t i) :=
      mul_nonneg (sub_nonneg.mpr (spread t i hi))
        (sub_nonneg.mpr (decreasing t (Nat.zero_le i)))
    linarith only [hg]
  have hh := sum_le_sum h
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_range, ← mul_sum] at hh
  simp only [Nat.cast_ofNat] at hh
  have hv : (∑ i ∈ range 6, charge t i ^ 2) + 6 * (0.61 * u ^ 2) ≤ 1.61 * u * s := hh
  simp_rw [mul_pow]
  rw [← mul_sum]
  change _ ≤ 39153 ^ 2 * s ^ 2
  linarith only [hv, sq_nonneg (732 * u - 161 * s), sq_nonneg s]

theorem distance (t : ℕ) :
    dist (show level t 0 ≤ level t 6 by unfold level; omega) ≤
      39200 * ∑ i ∈ range 6, charge t i := by
  have hp : 0 < ∑ i ∈ range 6, charge t i :=
    sum_pos (fun i _ => by unfold charge rate level; positivity) (by simp)
  have h := mean_band (mul_pos (by norm_num : (0 : ℝ) < 39153) hp)
    ((joined t 6 le_rfl).mono (six_sq t) le_rfl)
  rw [← mul_sum] at h
  have hs : ∑ _i ∈ range 6, charge t 5 ≤ ∑ i ∈ range 6, charge t i := by
    refine sum_le_sum fun i hi => decreasing t ?_
    have := mem_range.mp hi
    omega
  rw [sum_const, nsmul_eq_mul, card_range] at hs
  norm_num only [Nat.cast_ofNat] at hs
  apply (dist_triangle _ (by unfold level; omega)).trans
  rw [show 128 / (level t 6 : ℝ) ^ 2 = 128 * charge t 5 by
    unfold charge rate
    rw [← mul_div_assoc, mul_one]]
  linarith only [hp,h,hs]

end CollatzLocal.Descent.Record.Combined
end
