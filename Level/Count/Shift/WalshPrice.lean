module

public import Level.Count.Delay.DelayedTariff

/-!
# Reducing a range of depths to one delayed price

The successive quotients of the weight decrease. Up to depth 426
the quotients are constant on each of three intervals. Past that
depth the square of the weight is proportional to a fifth power.
For a fixed count, the largest ratio therefore occurs at the first
admissible depth.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed
noncomputable section

variable {d s j : ℕ}

def stepRatio (s : ℕ) : ℝ := delayWeight (s + 1) / delayWeight s

private theorem ratio_pos (s : ℕ) : 0 < stepRatio s :=
  div_pos (delayWeight_pos _) (delayWeight_pos _)

private def rate (s : ℕ) : ℕ := if s < 6 then 12460 else if s < 76 then 10695 else 10185

private theorem early_numerator :
    ∀ s < 426, unmarkedNum (s + 1 + 9) = rate s * unmarkedNum (s + 9) := by
  decide +kernel

private theorem ratio_early (hs : s < 426) : stepRatio s = (rate s : ℝ) / 10000 := by
  have hd : unmarkedDen (s + 1 + 9) = 10000 * unmarkedDen (s + 9) := by
    rw [unmarkedDen, unmarkedDen, min_eq_left (by omega : s + 1 + 9 ≤ 435),
      min_eq_left (by omega : s + 9 ≤ 435), show s + 1 + 9 = s + 9 + 1 by omega, pow_succ']
  rw [stepRatio, div_eq_iff (delayWeight_pos _).ne', delayWeight, delayWeight,
    unmarkedWeight_early (by omega : s + 1 + 9 ≤ 435),
    unmarkedWeight_early (by omega : s + 9 ≤ 435), early_numerator s hs, hd]
  push_cast
  ring

private theorem ratio_late (hs : 426 ≤ s) :
    stepRatio s ^ 2 = (((s : ℝ) + 10) / ((s : ℝ) + 9)) ^ 5 := by
  rw [stepRatio, div_pow, delayWeight, delayWeight,
    unmarkedWeight_late (by omega : 435 ≤ s + 1 + 9),
    unmarkedWeight_late (by omega : 435 ≤ s + 9),
    mul_div_mul_left _ _ (pow_ne_zero 2 (unmarkedWeight_pos 435).ne'),
    div_div_div_cancel_right₀ (by norm_num : (435 : ℝ) ^ 5 ≠ 0), ← div_pow,
    show s + 1 + 9 = s + 10 by omega]
  simp only [Nat.cast_add, Nat.cast_ofNat]

theorem stepRatio_antitone : Antitone stepRatio := by
  apply antitone_nat_of_succ_le
  intro s
  rcases lt_trichotomy s 425 with h | h | h
  · rw [ratio_early (by omega : s + 1 < 426), ratio_early (by omega : s < 426)]
    have hr : rate (s + 1) ≤ rate s := by unfold rate; split_ifs <;> omega
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by norm_num)
  · subst s
    apply le_of_sq_le_sq _ (ratio_pos _).le
    rw [ratio_late (by decide : 426 ≤ 425 + 1), ratio_early (by decide : 425 < 426)]
    norm_num [rate]
  · apply le_of_sq_le_sq _ (ratio_pos _).le
    rw [ratio_late (by omega : 426 ≤ s + 1), ratio_late (by omega : 426 ≤ s)]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith

/-- For a fixed number of observed marks, increasing the depth only reduces the charge. -/
theorem delayRatio_le (hs : d ≤ s) (hj : j ≤ d) :
    delayWeight s / delayWeight (s - j) ≤ delayWeight d / delayWeight (d - j) := by
  induction s, hs using Nat.le_induction with
  | base => exact le_rfl
  | succ s h ih =>
    refine le_trans ?_ ih
    rw [show s + 1 - j = s - j + 1 by omega,
      div_le_div_iff₀ (delayWeight_pos _) (delayWeight_pos _)]
    have hr := stepRatio_antitone (Nat.sub_le s j)
    rw [stepRatio, stepRatio, div_le_div_iff₀ (delayWeight_pos _) (delayWeight_pos _)] at hr
    exact hr.trans_eq (mul_comm _ _)

private theorem growth (hs : d ≤ s) {t : ℝ} (ht : stepRatio d ≤ t) :
    delayWeight s ≤ delayWeight d * t ^ (s - d) := by
  induction s, hs using Nat.le_induction with
  | base => simp
  | succ s h ih =>
    have hp := (ratio_pos _).le.trans ht
    have he := (div_le_iff₀ (delayWeight_pos s)).mp ((stepRatio_antitone h).trans ht)
    rw [show s + 1 - d = s - d + 1 by omega, pow_succ, ← mul_assoc]
    exact he.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right ih hp))

private theorem clipped (s : ℕ) : unmarkedWeight (min 435 s) ≤ unmarkedWeight s := by
  rcases le_total s 435 with h | h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  apply le_of_sq_le_sq _ (unmarkedWeight_pos _).le
  rw [unmarkedWeight_late h]
  refine le_mul_of_one_le_right (sq_nonneg _)
    ((one_le_div (by norm_num : (0 : ℝ) < 435 ^ 5)).mpr ?_)
  exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h) 5

private theorem before (hs : d ≤ s) (hu : d ≤ 900) (hj : j < d) :
    delayWeight s / delayWeight (s - j) ≤ delayWeight d * price (900 - d + j) := by
  refine (delayRatio_le hs hj.le).trans ?_
  rw [price, ite_eq_left (by omega : 900 - d + j ≤ 899),
    show 909 - (900 - d + j) = d - j + 9 by omega, mul_one_div]
  exact div_le_div_of_nonneg_left (delayWeight_pos _).le (unmarkedWeight_pos _) (clipped _)

private theorem beyond (hu : d ≤ 900) (hj : j < s) (hd : d ≤ j) {t : ℝ} (ht : stepRatio d ≤ t) :
    delayWeight s / delayWeight (s - j) ≤
      delayWeight d * (t ^ (900 - d + j - 899) / unmarkedWeight 10) := by
  refine (delayRatio_le (Nat.succ_le_of_lt hj) (Nat.le_succ j)).trans ?_
  rw [show j + 1 - j = 1 by omega, show 900 - d + j - 899 = j + 1 - d by omega,
    ← mul_div_assoc, show delayWeight 1 = unmarkedWeight 10 by rfl]
  exact div_le_div_of_nonneg_right (growth (by omega) ht) (unmarkedWeight_pos _).le

theorem tariff (hd : 76 ≤ d) (hs : d ≤ s) (hu : s ≤ 525) (hj : j < s) :
    delayWeight s / delayWeight (s - j) ≤ delayWeight d * price (900 - d + j) := by
  rcases lt_or_ge j d with h | h
  · exact before hs (by omega) h
  rw [price, ite_eq_right (by omega : ¬900 - d + j ≤ 899)]
  refine beyond (by omega) hj h ((stepRatio_antitone hd).trans ?_)
  rw [ratio_early (by decide : 76 < 426)]
  norm_num [rate]

def shortPrice (x : ℕ) : ℝ :=
  if x ≤ 899 then price x else (2139 / 2000 : ℝ) ^ (x - 899) / unmarkedWeight 10

theorem shortPrice_pos (x : ℕ) : 0 < shortPrice x := by
  rw [shortPrice]
  split
  · exact price_pos _
  exact div_pos (by positivity) (unmarkedWeight_pos _)

theorem tariff_short (hd : 41 ≤ d) (hs : d ≤ s) (hu : s ≤ 525) (hj : j < s) :
    delayWeight s / delayWeight (s - j) ≤ delayWeight d * shortPrice (900 - d + j) := by
  rw [shortPrice]
  rcases lt_or_ge j d with h | h
  · rw [ite_eq_left (by omega : 900 - d + j ≤ 899)]
    exact before hs (by omega) h
  rw [ite_eq_right (by omega : ¬900 - d + j ≤ 899)]
  refine beyond (by omega) hj h ((stepRatio_antitone hd).trans ?_)
  rw [ratio_early (by decide : 41 < 426)]
  norm_num [rate]

end
end CollatzLocal.Narrow.Delayed
end
