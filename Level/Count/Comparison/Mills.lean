module

public import Level.Count.Selection.ProfileCDF
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Mills ratio for the standard normal grid

The two rational tail bounds initialize the grid at 56. On each strip
the linear term of the Gaussian exponent integrates exactly. The
quadratic term stays between its values at the two endpoints.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

def mills (x : ℝ) : ℝ := cdf (-x) / pdf x

theorem mills_pos (x : ℝ) : 0 < mills x := div_pos (cdf_pos _) (pdf_pos _)

private theorem mills_times_pdf (x : ℝ) : mills x * pdf x = cdf (-x) :=
  div_mul_cancel₀ _ (pdf_pos x).ne'

/-- The normalizing constant cancels by comparison with the central ratio. -/
theorem cdf_neg_mills (x : ℝ) :
    cdf (-x) = mills x / (2 * mills 0) * Real.exp (-(x ^ 2) / 2) := by
  have he : 2 * mills 0 = (pdf 0)⁻¹ := by
    rw [mills, neg_zero, cdf_zero]
    ring
  have hp : pdf x = pdf 0 * Real.exp (-(x ^ 2) / 2) := by
    simp [pdf_eq]
  rw [he, div_inv_eq_mul, mul_assoc, ← hp, mills_times_pdf]

private def upperProxy (x : ℝ) : ℝ := cdf x + pdf x / x

private def lowerProxy (x : ℝ) : ℝ := cdf x + pdf x * x / (x ^ 2 + 1)

private theorem upper_deriv (x : ℝ) (hx : 0 < x) :
    HasDerivAt upperProxy (-pdf x / x ^ 2) x := by
  unfold upperProxy
  convert! (cdf_deriv x).fun_add
    ((pdf_deriv x).fun_div (hasDerivAt_id' x) hx.ne') using 1
  field_simp
  ring

private theorem lower_deriv (x : ℝ) :
    HasDerivAt lowerProxy (2 * pdf x / (x ^ 2 + 1) ^ 2) x := by
  unfold lowerProxy
  have hd := ((hasDerivAt_id' x).fun_pow 2).add_const 1
  have hne : x ^ 2 + 1 ≠ 0 := by positivity
  convert! (cdf_deriv x).fun_add
    (((pdf_deriv x).fun_mul (hasDerivAt_id' x)).fun_div hd hne) using 1
  norm_num
  field_simp
  ring

private theorem upper_limit : Tendsto upperProxy atTop (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => pdf 0 / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hz : Tendsto (fun t : ℝ => pdf t / t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
      exact div_nonneg (pdf_pos _).le ht'.le
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
    refine div_le_div_of_nonneg_right ?_ ht'.le
    rw [pdf_eq, pdf_eq]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [sq_nonneg t])) (by positivity)
  change Tendsto (fun t : ℝ => cdf t + pdf t / t) atTop (𝓝 1)
  simpa only [add_zero] using cdf_atTop.add hz

/-- Both rational comparisons hold throughout the positive half-line. -/
theorem mills_bounds {x : ℝ} (hx : 0 < x) :
    x / (x ^ 2 + 1) ≤ mills x ∧ mills x ≤ 1 / x := by
  have ha : StrictAntiOn upperProxy (Ioi (0 : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi _) ?_ ?_
    · exact fun t ht => (upper_deriv t ht).continuousAt.continuousWithinAt
    intro t ht
    have ht' : 0 < t := interior_subset ht
    rw [(upper_deriv t ht').deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (pdf_pos t)) (by positivity)
  have hm : StrictMono lowerProxy := strictMono_of_deriv_pos fun t => by
    rw [(lower_deriv t).deriv]
    have := pdf_pos t
    positivity
  have hu : 1 ≤ upperProxy x := by
    refine le_of_tendsto upper_limit ?_
    filter_upwards [eventually_gt_atTop x] with t ht
    exact (ha (mem_Ioi.mpr hx) (mem_Ioi.mpr (hx.trans ht)) ht).le
  have hl : lowerProxy x ≤ 1 := by
    refine ge_of_tendsto upper_limit ?_
    filter_upwards [eventually_gt_atTop x] with t ht
    refine (hm ht).le.trans ?_
    unfold lowerProxy upperProxy
    refine add_le_add le_rfl ?_
    rw [div_le_div_iff₀ (by positivity) (hx.trans ht)]
    linarith only [pdf_pos t]
  unfold lowerProxy at hl
  unfold upperProxy at hu
  rw [mills, cdf_neg, le_div_iff₀ (pdf_pos x), div_le_iff₀ (pdf_pos x)]
  constructor
  · rw [div_mul_eq_mul_div, mul_comm x (pdf x)]
    linarith only [hl]
  · rw [div_mul_eq_mul_div, one_mul]
    linarith only [hu]

theorem mills_56 :
    (56 : ℝ) / (56 * 56 + 1) ≤ mills 56 ∧ mills 56 ≤ 1 / 56 := by
  simpa only [sq] using mills_bounds (x := 56) (by norm_num)

/-- The integral of the linear exponential over a strip, including the middle cell. -/
def millsStrip (x h : ℝ) : ℝ := if x = 0 then h else (1 - Real.exp (-(x * h))) / x

private theorem strip_integral (x h : ℝ) :
    millsStrip x h = ∫ t in (0 : ℝ)..h, Real.exp (-(x * t)) := by
  by_cases hx : x = 0
  · subst x
    simp [millsStrip]
  have he : (fun t : ℝ => Real.exp (-(x * t))) = fun t => Real.exp (-x * t) := by
    simp only [neg_mul]
  rw [millsStrip, ite_eq_right hx, he, intervalIntegral.integral_comp_mul_left Real.exp
    (neg_ne_zero.mpr hx), integral_exp, mul_zero, Real.exp_zero, smul_eq_mul, neg_mul, inv_neg]
  ring

private theorem shifted_pdf (x t : ℝ) :
    pdf (x + t) = pdf x * (Real.exp (-(x * t)) * Real.exp (-(t ^ 2) / 2)) := by
  rw [pdf_eq, pdf_eq, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem mills_split (x h : ℝ) :
    mills x = (∫ t in (0 : ℝ)..h, Real.exp (-(x * t)) * Real.exp (-(t ^ 2) / 2)) +
      Real.exp (-(x * h)) * mills (x + h) * Real.exp (-(h ^ 2) / 2) := by
  have hi : cdf (x + h) - cdf x =
      pdf x * (∫ t in (0 : ℝ)..h, Real.exp (-(x * t)) * Real.exp (-(t ^ 2) / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    simp only [← shifted_pdf, intervalIntegral.integral_comp_add_left, add_zero, cdf_sub]
  apply mul_right_cancel₀ (pdf_pos x).ne'
  have he := mills_times_pdf (x + h)
  rw [cdf_neg, shifted_pdf] at he
  rw [mills_times_pdf, cdf_neg]
  linarith only [he, hi]

/-- The two estimates remain valid when the grid crosses the origin. -/
theorem mills_step (x h : ℝ) (hh : 0 ≤ h) :
    (millsStrip x h + Real.exp (-(x * h)) * mills (x + h)) * Real.exp (-(h ^ 2) / 2)
      ≤ mills x ∧
    mills x ≤ millsStrip x h +
      Real.exp (-(x * h)) * mills (x + h) * Real.exp (-(h ^ 2) / 2) := by
  let E := fun t : ℝ => Real.exp (-(x * t))
  let Q := fun t : ℝ => Real.exp (-(t ^ 2) / 2)
  have he : Continuous E := by unfold E; fun_prop
  have hq : Continuous Q := by unfold Q; fun_prop
  have hprod : IntervalIntegrable (fun t => E t * Q t) volume 0 h :=
    (he.mul hq).intervalIntegrable _ _
  have hl : (∫ t in (0 : ℝ)..h, E t) * Q h ≤ ∫ t in (0 : ℝ)..h, E t * Q t := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on hh
      ((he.mul continuous_const).intervalIntegrable _ _) hprod fun t ht => ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    linarith only [pow_le_pow_left₀ ht.1 ht.2 2]
  have hu : (∫ t in (0 : ℝ)..h, E t * Q t) ≤ ∫ t in (0 : ℝ)..h, E t := by
    refine intervalIntegral.integral_mono_on hh hprod (he.intervalIntegrable _ _) fun t _ => ?_
    refine mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr ?_)
    linarith only [sq_nonneg t]
  rw [mills_split x h, strip_integral, add_mul]
  exact ⟨add_le_add hl le_rfl, add_le_add hu le_rfl⟩

end
end CollatzLocal.Narrow.Gauss
end
