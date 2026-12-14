module

public import Level.Count.Comparison.LateGrid
public import Level.Five.VisitTailFair
public import Level.Five.MarkedStreamMoment
public import Level.Five.ClockLate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Endpoint omissions for the late schedule

A miss at either endpoint forces a deviation of at least half the
increase of the clock radius in a prefix of at most 15 percent of
the current date. Hoeffding's bound then pays for both tails.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime Five

private theorem late_tail_exp {D v N : ℕ} (hD : 200000000 ≤ D)
    (hv : 38 * D ≤ 100000 * v) (hN : 1 ≤ N) (hND : 100 * N ≤ 15 * D) :
    Real.exp (-2 * ((v : ℝ) / 2) ^ 2 / N) ≤ 1 / (2 * (D : ℝ) ^ 3) := by
  have hd : (200000000 : ℝ) ≤ D := by exact_mod_cast hD
  have hd0 : 0 < (D : ℝ) := by linarith only [hd]
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hn' : 100 * (N : ℝ) ≤ 15 * D := by exact_mod_cast hND
  have hv' : 38 * (D : ℝ) ≤ 100000 * v := by exact_mod_cast hv
  have hlog : Real.log ((2 : ℝ) ^ 27) ≤ 19 := by
    rw [Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  have hl := late_log_bound (by positivity) (show (2 : ℝ)^27 ≤ D by linarith only [hd])
    (by norm_num) hlog
  have he : Real.log (2 * (D : ℝ) ^ 3) ≤ 0.00000045 * D := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith only [hd, hl, Real.log_two_lt_d9]
  have hb : -2 * ((v : ℝ) / 2) ^ 2 / N ≤ -Real.log (2 * (D : ℝ) ^ 3) := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_right he hn.le,
      mul_le_mul_of_nonneg_left hn' hd0.le, pow_le_pow_left₀ (by positivity) hv' 2,
      sq_nonneg (D : ℝ)]
  refine (Real.exp_le_exp.mpr hb).trans_eq ?_
  rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

private theorem fair_union (S : Finset BWord) (P Q : BWord → Prop)
    [DecidablePred P] [DecidablePred Q] :
    bmass (S.filter fun w => P w ∨ Q w) ≤ bmass (S.filter P) + bmass (S.filter Q) := by
  unfold bmass
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  by_cases hp : P w <;> by_cases hq : Q w <;> simp [hp, hq]

theorem late_endpoint_tail (j : ℕ) {U : ℕ} (hU : 2 * lateStep j + lateGap j ≤ U) :
    bmass ((allWords U).filter fun w =>
      ones (w.take (2 * lateStep j + lateGap j)) < lateStep j ∨
      lateStep j ≤ ones (w.take (2 * lateStep j - lateGap j - 1))) ≤
      1 / (lateD j : ℝ) ^ 3 := by
  have hd := lateD_min j
  obtain ⟨hl, hu⟩ := lateStep_bounds j
  obtain ⟨hv, hv'⟩ := lateGap_bounds j
  have hp : 1 ≤ 2 * lateStep j + lateGap j := by omega
  have hm : 1 ≤ 2 * lateStep j - lateGap j - 1 := by omega
  have hr := late_tail_exp hd hv hp (by omega)
  have hs := late_tail_exp hd hv hm (by omega)
  have hleft := take_ones_lt_le (d := lateStep j) (x := (lateGap j : ℝ) / 2)
    hp hU (by positivity) (by push_cast; linarith)
  have hright := take_ones_ge_le (d := lateStep j) (x := (lateGap j : ℝ) / 2)
    hm (show 2 * lateStep j - lateGap j - 1 ≤ U by omega) (by positivity) (by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      linarith)
  refine (fair_union _ _ _).trans ((add_le_add (hleft.trans hr) (hright.trans hs)).trans_eq ?_)
  have hd0 : 0 < lateD j := by omega
  field_simp
  ring

/-- Every word outside the two exceptional tails reaches the fresh
count at a duration compatible with the next clock window. -/
theorem late_endpoint_window {j T : ℕ} {w : BWord}
    (hl : 2 * lateD j ≤ T + lateR j) (hu : T ≤ 2 * lateD j + lateR j)
    (hw : ¬(ones (w.take (2 * lateStep j + lateGap j)) < lateStep j ∨
      lateStep j ≤ ones (w.take (2 * lateStep j - lateGap j - 1)))) :
    lateStep j ≤ ones w ∧
    2 * lateD (j + 1) ≤ T + Marked.stop (lateStep j) w + lateR (j + 1) ∧
    T + Marked.stop (lateStep j) w ≤ 2 * lateD (j + 1) + lateR (j + 1) := by
  obtain ⟨hv, hm⟩ := not_or.mp hw
  have h : lateStep j ≤ ones w := by
    have he := congrArg ones (List.take_append_drop (2 * lateStep j + lateGap j) w)
    rw [ones_append] at he
    omega
  have h₁ : Marked.stop (lateStep j) w ≤ 2 * lateStep j + lateGap j :=
    ((Marked.count_at_stop h (2 * lateStep j + lateGap j)).resolve_right fun hz => hv hz.2).1
  have h₂ : 2 * lateStep j - lateGap j - 1 < Marked.stop (lateStep j) w := by
    rcases Marked.count_at_stop h (2 * lateStep j - lateGap j - 1) with ⟨_, he⟩ | he
    · omega
    exact he.1
  refine ⟨h, ?_⟩
  have xd : lateD j + lateStep j = lateD (j + 1) :=
    Nat.add_sub_of_le (lateD_lt j).le
  have xr : lateR j + lateGap j = lateR (j + 1) :=
    Nat.add_sub_of_le (lateR_lt j).le
  omega

end CollatzLocal.Narrow
end
