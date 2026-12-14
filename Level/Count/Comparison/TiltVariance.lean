module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# A three-interval variance bound for the four-point comparison

For a fixed trial center the loss is convex in the weight ratio. The
rational endpoints 1, 8/3 and 16/5 suffice. At the last endpoint the
center reaches zero and increasing the ratio only helps. The cubic
Taylor polynomial supplies both nontrivial endpoint estimates.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss
open Real

namespace Tilt

noncomputable def rate (s : ℝ) := (1515 / 1000 : ℝ) * s / (1 + s)

private theorem cubic {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ exp t := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg ht 4)
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem estimate {s u a c : ℝ} (hs : 0 ≤ s) (hu : 0 < u)
    (ha : 0 ≤ a) (hu' : a ≤ 1.515 * log u)
    (hp : c * (1 + s) ^ 3 ≤ a * (1 + s) ^ 2 + a ^ 2 * s * (1 + s) / 2 + a ^ 3 * s ^ 2 / 6) :
    1 + c * s ≤ u ^ rate s := by
  have hd : 0 < 1 + s := by linarith
  have ht : a * s / (1 + s) ≤ log u * rate s := by
    rw [rate, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd.le
    linarith only [mul_le_mul_of_nonneg_right hu' hs]
  rw [Real.rpow_def_of_pos hu]
  refine le_trans ?_ (Real.exp_le_exp.mpr ht)
  refine le_trans ?_ (cubic (by positivity : 0 ≤ a * s / (1 + s)))
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hp hs]

variable {s : ℝ}

theorem left (hs : 0 ≤ s) (hS : s ≤ 0.309) : 1 + 1.35*s ≤ (8/3 : ℝ) ^ rate s := by
  have h2 : s ^ 2 ≤ 0.309 * s := by nlinarith
  have h3 : s ^ 3 ≤ 0.309 ^ 2 * s := by nlinarith [mul_le_mul_of_nonneg_right h2 hs]
  refine estimate (a := 1.485) hs (by norm_num) (by norm_num) ?_ ?_
  · rw [show (8:ℝ) / 3 = 2 ^ 3 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    linarith only [Real.log_two_gt_d9, Real.log_three_lt_d9]
  · linarith only [hs, hS, h2, h3]

theorem right (hs : 0 ≤ s) (hS : s ≤ 0.309) : 1 + 1.66*s ≤ (16/5 : ℝ) ^ rate s := by
  have h2 : s ^ 2 ≤ 0.309 * s := by nlinarith
  have h3 : s ^ 3 ≤ 0.309 ^ 2 * s := by nlinarith [mul_le_mul_of_nonneg_right h2 hs]
  refine estimate (a := 1.759) hs (by norm_num) (by norm_num) ?_ ?_
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15 / 16)
    rw [show (16:ℝ) / 5 = 3 / (15 / 16) by norm_num, Real.log_div (by norm_num) (by norm_num)]
    linarith only [Real.log_three_gt_d9, h]
  · linarith only [hs, hS, h2, h3]

def bill (s h u : ℝ) := u * (h + h ^ 2 * s) + (1 - h) + (1 - h) ^ 2 * s

def factor (s h : ℝ) := 2 * (0.515 + h) * (1 - (0.515 + h) * s)

def Valid (s h u : ℝ) := bill s h u ≤ factor s h * u ^ rate s

private theorem nonneg {h : ℝ} (hs : 0 ≤ s) (hS : s ≤ 0.309)
    (hh : 0 ≤ h) (hH : h ≤ 1 / 2) : 0 ≤ factor s h := by
  unfold factor
  have ht : 0 ≤ 1 - (0.515 + h) * s := by
    nlinarith only [hs, hS, mul_le_mul_of_nonneg_right hH hs]
  exact mul_nonneg (by positivity) ht

private theorem interp {a b u h : ℝ} (hs : 0 ≤ s) (hS : s ≤ 0.309)
    (hh : 0 ≤ h) (hH : h ≤ 1 / 2) (ha : 0 ≤ a) (hu : u ∈ Set.Icc a b)
    (hla : Valid s h a) (hlb : Valid s h b) : Valid s h u := by
  have hab := hu.1.trans hu.2
  have hp : 0 ≤ rate s := by unfold rate; positivity
  have hp' : rate s ≤ 1 := by
    unfold rate
    rw [div_le_iff₀ (by positivity)]
    linarith only [hS]
  rw [← segment_eq_Icc hab] at hu
  obtain ⟨v, w, hv, hw, hvw, rfl⟩ := hu
  have hc := (Real.concaveOn_rpow hp hp').2 (Set.mem_Ici.mpr ha)
    (Set.mem_Ici.mpr (ha.trans hab)) hv hw hvw
  simp only [smul_eq_mul] at hc ⊢
  unfold Valid
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (nonneg hs hS hh hH))
  calc
    _ = v * bill s h a + w * bill s h b := by
      unfold bill
      linear_combination -((1 - h) + (1 - h) ^ 2 * s) * hvw
    _ ≤ v * (factor s h * a ^ rate s) + w * (factor s h * b ^ rate s) :=
      add_le_add (mul_le_mul_of_nonneg_left hla hv) (mul_le_mul_of_nonneg_left hlb hw)
    _ = _ := by ring

private theorem trial {u h c : ℝ} (hs : 0 ≤ s) (hS : s ≤ 0.309)
    (hh : 0 ≤ h) (hH : h ≤ 1 / 2) (hc : 0 ≤ c)
    (hl : bill 0 h u ≤ factor 0 h)
    (hr : bill 0.309 h u ≤ factor 0.309 h * (1 + c * 0.309))
    (hu : 1 + c * s ≤ u ^ rate s) : Valid s h u := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (nonneg hs hS hh hH))
  have hp : 0 ≤ 2 * (0.515 + h) ^ 2 * c * s * (0.309 - s) := by
    have : 0 ≤ 0.309 - s := by linarith
    positivity
  unfold bill factor at *
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hS),
    mul_le_mul_of_nonneg_left hr hs, hp]

theorem choose {u : ℝ} (hs : 0 ≤ s) (hS : s ≤ 0.309) (hu : 1 ≤ u) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 / 2 ∧ Valid s h u := by
  rcases le_total u (8 / 3) with hl | hl
  · refine ⟨0.28, by norm_num, by norm_num,
      interp (a := 1) (b := 8 / 3) hs hS (by norm_num) (by norm_num) (by norm_num) ⟨hu, hl⟩ ?_ ?_⟩
    · apply trial (c := 0) hs hS <;> norm_num [bill, factor]
    · exact trial (c := 1.35) hs hS (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [bill, factor]) (by norm_num [bill, factor]) (left hs hS)
  rcases le_total u (16 / 5) with hr | hr
  · refine ⟨0.14, by norm_num, by norm_num,
      interp (a := 8 / 3) (b := 16 / 5) hs hS (by norm_num) (by norm_num) (by norm_num)
        ⟨hl, hr⟩ ?_ ?_⟩
    · exact trial (c := 1.35) hs hS (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [bill, factor]) (by norm_num [bill, factor]) (left hs hS)
    · exact trial (c := 1.66) hs hS (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [bill, factor]) (by norm_num [bill, factor]) (right hs hS)
  refine ⟨0, le_rfl, by norm_num, ?_⟩
  have h0 : 0 ≤ rate s := by unfold rate; positivity
  have hab := (right hs hS).trans (Real.rpow_le_rpow (by norm_num) hr h0)
  apply trial hs hS le_rfl (by norm_num) (by norm_num : (0 : ℝ) ≤ 1.66) _ _ hab <;>
    norm_num [bill, factor]

end Tilt

/-- Weighted four-point estimate, with just three possible centers. -/
theorem short_variance (s u : ℝ) (hs : 0 ≤ s) (hS : s ≤ 309 / 1000) (hu : 1 ≤ u) :
    ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 / 2 ∧
      u * ((1 / 2 + h * s) ^ 2 - 1 / 4) +
      2 * u ^ ((1515 / 1000 : ℝ) * s / (1 + s)) * ((1 / 2 - (515 / 1000 + h) * s) ^ 2 - 1 / 4) +
      ((1 / 2 + (1 - h) * s) ^ 2 - 1 / 4) ≤ 0 := by
  obtain ⟨h, hh, hH, hv⟩ := Tilt.choose hs (by linarith) hu
  refine ⟨h, hh, hH, ?_⟩
  unfold Tilt.Valid Tilt.bill Tilt.factor Tilt.rate at hv
  linarith only [mul_le_mul_of_nonneg_left hv hs]

end CollatzLocal.Narrow.Gauss
end
