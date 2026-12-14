module

public import Level.Count.Comparison.GaussLogBits
public import Level.Count.Comparison.Mills
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the integer audit to the normal probability inequalities

By normalization at zero, the negative log probability at −x is
`log 2 + log R(0) - log R(x) + x^2 / 2`. The two log ratios use the same
fixed point scale, which cancels. Each charge unit represents 4096 units
of the finer logarithm grid, since 4096 · 65536 = 2^28.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

private theorem cellNumerator_cast (i : ℕ) :
    (cellNumerator i : ℝ) = ((i : ℝ) - 3072) ^ 2 * 10 ^ 23 * 2 ^ 28 := by
  unfold cellNumerator
  rcases le_total i 3072 with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub h]

private theorem quadratic_bounds (i : ℕ) {y Y : ℕ} (hy0 : 0 < y)
    (hy : (y : ℝ) ≤ 10 ^ 23 * Real.log 2) (hY : 10 ^ 23 * Real.log 2 ≤ Y) :
    let q : ℕ := cellNumerator i / (2 * 512 ^ 2 * Y)
    let Q : ℕ := LogBits.rounded true (cellNumerator i) (2 * 512 ^ 2 * y)
    (q : ℝ) * Real.log 2 ≤ 2 ^ 28 * ((((i : ℝ) - 3072) / 512) ^ 2 / 2) ∧
    2 ^ 28 * ((((i : ℝ) - 3072) / 512) ^ 2 / 2) ≤ (Q : ℝ) * Real.log 2 := by
  intro q Q
  have hq : (q : ℝ) * (2 * 512 ^ 2 * Y) ≤ cellNumerator i := by
    exact_mod_cast Nat.div_mul_le_self (cellNumerator i) (2 * 512 ^ 2 * Y)
  have hQ : (cellNumerator i : ℝ) ≤ (Q : ℝ) * (2 * 512 ^ 2 * y) := by
    exact_mod_cast LogBits.rounded_up (cellNumerator i) (by positivity : 0 < 2 * 512 ^ 2 * y)
  rw [cellNumerator_cast] at hq hQ
  constructor
  · linarith only [hq, mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg (α := ℝ) q)]
  · linarith only [hQ, mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) Q)]

private theorem ratio_bounds {x : ℝ} {l u : ℕ} (hp : 0 < l)
    (hl : (l : ℝ) ≤ 2 ^ 128 * mills x) (hu : 2 ^ 128 * mills x ≤ u) :
    (logBits l false 28 : ℝ) * Real.log 2 ≤
        2 ^ 28 * (Real.log (2 ^ 128) + Real.log (mills x)) ∧
    2 ^ 28 * (Real.log (2 ^ 128) + Real.log (mills x)) ≤
        (logBits u true 28 : ℝ) * Real.log 2 := by
  have hm := mills_pos x
  have hv : 0 < (2 : ℝ) ^ 128 * mills x := by positivity
  have hup : 0 < u := Nat.cast_pos.mp (hv.trans_le hu)
  rw [← Real.log_mul (by positivity) hm.ne']
  exact ⟨(logBits_lower hp 28).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hp) hl) (by positivity)),
    (mul_le_mul_of_nonneg_left (Real.log_le_log hv hu) (by positivity)).trans
      (logBits_upper hup 28)⟩

private theorem log_cdf_mills (x : ℝ) :
    Real.log (cdf (-x)) = Real.log (mills x) - (Real.log 2 + Real.log (mills 0)) - x ^ 2 / 2 := by
  have hx := mills_pos x
  have hz := mills_pos 0
  rw [cdf_neg_mills, Real.log_mul (by positivity) (by positivity),
    Real.log_div hx.ne' (by positivity), Real.log_mul (by positivity) hz.ne', Real.log_exp]
  ring

private theorem log_charge (x : ℝ) (a : ℕ) :
    Real.log (cdf x ^ 65536 * (2 : ℝ) ^ a) = 65536 * Real.log (cdf x) + a * Real.log 2 := by
  have hp := cdf_pos x
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Nat.cast_ofNat]

/-- A single audited pair of charges at index `i`, for any certified
Mills intervals at this index and at zero. No restriction on the sign of
the grid coordinate is needed. -/
theorem auditCell_sound {y Y l0 u0 i l u a b : ℕ}
    (hy : (y : ℝ) ≤ 10 ^ 23 * Real.log 2) (hY : 10 ^ 23 * Real.log 2 ≤ Y)
    (hl0 : (l0 : ℝ) ≤ 2 ^ 128 * mills 0) (hu0 : 2 ^ 128 * mills 0 ≤ u0)
    (hl : (l : ℝ) ≤ 2 ^ 128 * mills (((i : ℝ) - 3072) / 512))
    (hu : 2 ^ 128 * mills (((i : ℝ) - 3072) / 512) ≤ u)
    (check : auditCell y Y l0 u0 i l u a b = true) :
    cdf (6 - (i : ℝ) / 512) ^ 65536 * (2 : ℝ) ^ a ≤ 1 ∧
    1 ≤ cdf (6 - (i : ℝ) / 512) ^ 65536 * (2 : ℝ) ^ b := by
  simp only [auditCell, decide_eq_true_eq] at check
  obtain ⟨hy0, hp0, hp, ha, hb⟩ := check
  obtain ⟨hql, hqu⟩ := quadratic_bounds i hy0 hy hY
  obtain ⟨hlz, huz⟩ := ratio_bounds hp0 hl0 hu0
  obtain ⟨hlx, hux⟩ := ratio_bounds hp hl hu
  have he := log_cdf_mills (((i : ℝ) - 3072) / 512)
  have hpos := cdf_pos (-(((i : ℝ) - 3072) / 512))
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [show 6 - (i : ℝ) / 512 = -(((i : ℝ) - 3072) / 512) by ring]
  constructor
  · apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
    rw [log_charge, Real.log_one]
    rcases ha with ha | ha
    · rw [ha, Nat.cast_zero, zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos hpos.le (cdf_lt_one _).le)
    have h := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr ha) ht
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [he]
    apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4096)).mp
    linear_combination h + hql + hlz + hux
  · apply (Real.log_le_log_iff zero_lt_one (by positivity)).mp
    rw [log_charge, Real.log_one]
    have h := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hb) ht
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
    rw [he]
    apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4096)).mp
    linear_combination h + hqu + huz + hlx

end CollatzLocal.Narrow.Gauss
end
