module

public import Level.Count.Power.PowerLimited

/-!
# Unmarked comparison with a constant interval after 145

The original comparison is retained through conductor 145. Its last value
dominates the plain profile up to 285. From 286 onwards the plain
denominator is sufficient for both the selector and the fifth powers.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax
open Finset CollatzPosDens Five
noncomputable section

def weight (s : ℕ) : ℝ := max (unmarkedWeight s) (earlyPeak (min s 145))

def Early : Prop := ∀ s ≤ 145, PowerAt s (mixedWeight s)
def Initial : Prop := ∀ s < 1158, PowerAt s (weight s)
def Profile : Prop := ∀ s, PowerAt s (weight s)

theorem weight_pos (s : ℕ) : 0 < weight s :=
  lt_of_lt_of_le (unmarkedWeight_pos s) (le_max_left _ _)

theorem Profile.primitive (h : Profile) : PrimitiveProfile :=
  fun s x hx => (h s x hx).trans
    (one_div_le_one_div_of_le (unmarkedWeight_pos _) (le_max_left _ _))

theorem Profile.squared (h : Profile) (s : ℕ) (x : ResidueGroup s) (hx : IsUnit x) :
    ‖refLawDft s x‖ ^ 2 ≤ 1 / weight s ^ 2 := by
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ (norm_nonneg _) (h s x hx) 2

variable {s j : ℕ}

theorem weight_early (hs : s ≤ 145) : weight s = mixedWeight s := by
  rw [weight,min_eq_left hs]
  rfl

theorem cutoff : 162500 ≤ earlyPeak 145 ∧ earlyPeak 145 ≤ 162603 := by
  have hu (a b k : ℕ) (hh : earlyNum a b k 145 ≤ 162603 * earlyDen k 145) :
      earlyWeight a b k 145 ≤ 162603 := by
    rw [earlyWeight,div_le_iff₀ (by unfold earlyDen; positivity)]
    exact_mod_cast hh
  constructor
  · refine le_max_of_le_right (le_max_of_le_left ?_)
    rw [earlyWeight,le_div_iff₀ (by unfold earlyDen; positivity)]
    exact_mod_cast (show 162500 * earlyDen 145 145 ≤ earlyNum 10815 10400 145 145 by
      decide +kernel)
  exact max_le (hu _ _ _ (by decide +kernel))
    (max_le (hu _ _ _ (by decide +kernel)) (hu _ _ _ (by decide +kernel)))

theorem crossing : unmarkedWeight 285 ≤ 162500 ∧
    162603 ≤ unmarkedWeight 286 ∧ unmarkedWeight 286 ≤ 163810 := by
  rw [unmarkedWeight_early (by decide : 285 ≤ 435),unmarkedWeight_early (by decide : 286 ≤ 435),
    div_le_iff₀ (Nat.cast_pos.mpr (unmarkedDen_pos _)),
    le_div_iff₀ (Nat.cast_pos.mpr (unmarkedDen_pos _)),
    div_le_iff₀ (Nat.cast_pos.mpr (unmarkedDen_pos _))]
  exact_mod_cast (show unmarkedNum 285 ≤ 162500 * unmarkedDen 285 ∧
      162603 * unmarkedDen 286 ≤ unmarkedNum 286 ∧ unmarkedNum 286 ≤ 163810 * unmarkedDen 286 by
    decide +kernel)

theorem weight_high (hs : 286 ≤ s) : weight s = unmarkedWeight s := by
  rw [weight,min_eq_right (by omega : 145 ≤ s),max_eq_left]
  exact cutoff.2.trans (crossing.2.1.trans (unmarkedWeight_mono (by decide) hs))

theorem weight_flat (hs : 145 ≤ s) (ht : s ≤ 285) : weight s = earlyPeak 145 := by
  rw [weight,min_eq_right hs,max_eq_right]
  exact (unmarkedWeight_mono (by omega) ht).trans (crossing.1.trans cutoff.1)

theorem weight_anchor (hs : 145 ≤ s) : 162500 ≤ weight s := by
  rw [weight,min_eq_right hs]
  exact le_max_of_le_right cutoff.1

theorem high_cap (hs : 286 ≤ s) (ht : s < 1158) : unmarkedWeight s ≤ 30000000 :=
  (unmarkedWeight_mono (by omega) (show s ≤ 1157 by omega)).trans
    (unmarked_cap (by decide) (by decide))

private theorem bottom_growth {r : ℕ} (hr : 37 ≤ r) (hr' : r < 80) :
    163810 ≤ Swap.t ^ (286-r) * weight r := by
  rw [weight_early (by omega)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (show earlyWeight 10840 10450 122 r ≤ mixedWeight r from
      le_max_of_le_right (le_max_left _ _)) (pow_pos Weight.t_pos _).le)
  rw [Swap.t,div_pow,earlyWeight,div_mul_div_comm,
    le_div_iff₀ (by unfold earlyDen; positivity)]
  exact_mod_cast (show ∀ d < 80, 37 ≤ d →
    163810 * (40 ^ (286-d) * earlyDen 122 d) ≤
      41 ^ (286-d) * earlyNum 10840 10450 122 d by decide +kernel) r hr' hr

theorem weight_growth (hs : 286 ≤ s) (hj : j < 250) :
    weight s ≤ Swap.t ^ j * weight (s-j) := by
  rw [weight_high hs]
  by_cases h : 286 ≤ s-j
  · rw [weight_high h]
    simpa only [Nat.sub_sub_self (by omega : j ≤ s)] using
      unmarked_growth (d := s-j) (by omega) (Nat.sub_le s j)
  have step (n : ℕ) (hn : s-286+n ≤ j) {B : ℝ} (hB : B ≤ weight (s-j))
      (h₁ : 163810 ≤ Swap.t ^ n * B) : unmarkedWeight s ≤ Swap.t ^ j * weight (s-j) := by
    refine (unmarked_growth (by decide : 85 ≤ 286) hs).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ Weight.t_gt_one.le hn) (weight_pos _).le)
    rw [pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (crossing.2.2.trans
      (h₁.trans (mul_le_mul_of_nonneg_left hB (pow_pos Weight.t_pos _).le)))
      (pow_pos Weight.t_pos _).le
  by_cases h₁ : 145 ≤ s-j
  · exact step 1 (by omega) (weight_anchor h₁) (by norm_num [Swap.t])
  by_cases h₂ : 80 ≤ s-j
  · have hB : 10000 ≤ weight (s-j) := by
      rw [weight_early (by omega)]
      exact mixed_start h₂ (by omega)
    exact step 141 (by omega) hB (by norm_num [Swap.t])
  exact step (286-(s-j)) (by omega) le_rfl (bottom_growth (by omega) (not_le.mp h₂))

end
end CollatzLocal.Narrow.Relax
end
