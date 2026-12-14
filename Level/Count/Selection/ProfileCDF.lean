module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Standard normal probabilities and quantiles

The density and distribution function use the probability measure of
mean zero and variance one. Quantiles will only be used in the open unit
interval.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

def pdf : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1

def cdf : ℝ → ℝ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)

def quantile : ℝ → ℝ := Function.invFun cdf

theorem pdf_eq (x : ℝ) :
    pdf x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [pdf, ProbabilityTheory.gaussianPDFReal]

theorem pdf_neg (x : ℝ) : pdf (-x) = pdf x := by rw [pdf_eq, pdf_eq, neg_sq]

theorem pdf_pos (x : ℝ) : 0 < pdf x :=
  ProbabilityTheory.gaussianPDFReal_pos _ _ _ one_ne_zero

theorem pdf_deriv (x : ℝ) : HasDerivAt pdf (-x * pdf x) x := by
  have h : HasDerivAt (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-(y ^ 2) / 2)) (-x * pdf x) x := by
    convert! (((((hasDerivAt_id' x).fun_pow 2).neg.div_const 2).exp).const_mul
      (Real.sqrt (2 * Real.pi))⁻¹) using 1
    rw [pdf_eq]
    norm_num
    ring
  exact (funext pdf_eq).symm ▸ h

theorem pdf_continuous : Continuous pdf := continuous_iff_continuousAt.mpr
  fun x => (pdf_deriv x).continuousAt

theorem cdf_integral (x : ℝ) : cdf x = ∫ y in Iic x, pdf y := by
  rw [cdf, ProbabilityTheory.cdf_eq_real, measureReal_def,
    ProbabilityTheory.gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  · rfl
  exact integral_nonneg fun y => (pdf_pos y).le

theorem cdf_sub (x y : ℝ) : cdf x - cdf y = ∫ z in y..x, pdf z := by
  have h : Integrable pdf := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  rw [cdf_integral, cdf_integral]
  exact intervalIntegral.integral_Iic_sub_Iic h.integrableOn h.integrableOn

theorem cdf_deriv (x : ℝ) : HasDerivAt cdf (pdf x) x := by
  have h := intervalIntegral.integral_hasDerivAt_right (pdf_continuous.intervalIntegrable 0 x)
    pdf_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter pdf_continuous.continuousAt
  have he : cdf = fun y => (∫ z in (0 : ℝ)..y, pdf z) + cdf 0 :=
    funext fun y => sub_eq_iff_eq_add.mp (cdf_sub y 0)
  exact he.symm ▸ h.add_const (cdf 0)

theorem cdf_continuous : Continuous cdf :=
  continuous_iff_continuousAt.mpr fun x => (cdf_deriv x).continuousAt

theorem cdf_strict : StrictMono cdf := strictMono_of_deriv_pos fun x => by
  rw [(cdf_deriv x).deriv]
  exact pdf_pos x

theorem cdf_pos (x : ℝ) : 0 < cdf x :=
  (ProbabilityTheory.cdf_nonneg (ProbabilityTheory.gaussianReal 0 1) (x - 1)).trans_lt
    (cdf_strict (sub_lt_self _ zero_lt_one))

theorem cdf_lt_one (x : ℝ) : cdf x < 1 :=
  (cdf_strict (lt_add_one x)).trans_le (ProbabilityTheory.cdf_le_one _ _)

theorem cdf_mem (x : ℝ) : cdf x ∈ Ioo 0 1 := ⟨cdf_pos x, cdf_lt_one x⟩

theorem cdf_atBot : Tendsto cdf atBot (𝓝 0) := ProbabilityTheory.tendsto_cdf_atBot _

theorem cdf_atTop : Tendsto cdf atTop (𝓝 1) := ProbabilityTheory.tendsto_cdf_atTop _

theorem cdf_neg (x : ℝ) : cdf (-x) = 1 - cdf x := by
  have h (y : ℝ) : cdf (-y) + cdf y = cdf (-x) + cdf x := by
    have he : cdf x - cdf y = cdf (-y) - cdf (-x) := by
      rw [cdf_sub, cdf_sub, ← intervalIntegral.integral_comp_neg]
      simp only [pdf_neg]
    linarith
  have ht : Tendsto (fun y => cdf (-y) + cdf y) atTop (𝓝 (0 + 1)) :=
    (cdf_atBot.comp tendsto_neg_atTop_atBot).add cdf_atTop
  have eq := tendsto_nhds_unique ht (tendsto_const_nhds.congr fun y => (h y).symm)
  linarith

theorem cdf_zero : cdf 0 = 1 / 2 := by
  have h := cdf_neg 0
  rw [neg_zero] at h
  linarith

theorem quantile_cdf (x : ℝ) : quantile (cdf x) = x :=
  Function.leftInverse_invFun cdf_strict.injective x

theorem cdf_quantile {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : cdf (quantile p) = p := by
  obtain ⟨a, ha⟩ := (cdf_atBot.eventually (gt_mem_nhds hp.1)).exists
  obtain ⟨b, hb⟩ := (cdf_atTop.eventually (lt_mem_nhds hp.2)).exists
  exact Function.invFun_eq (intermediate_value_univ a b cdf_continuous ⟨le_of_lt ha, le_of_lt hb⟩)

theorem quantile_strict : StrictMonoOn quantile (Ioo 0 1) := by
  intro a ha b hb hab
  rwa [← cdf_strict.lt_iff_lt, cdf_quantile ha, cdf_quantile hb]

theorem quantile_continuousAt {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : ContinuousAt quantile p := by
  apply quantile_strict.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds hp)
  have he : quantile '' Ioo 0 1 = univ :=
    eq_univ_of_forall fun x => ⟨cdf x, cdf_mem x, quantile_cdf x⟩
  rw [he]
  exact univ_mem

theorem quantile_deriv {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt quantile (pdf (quantile p))⁻¹ p :=
  (cdf_deriv _).of_local_left_inverse (quantile_continuousAt hp) (pdf_pos _).ne'
    ((isOpen_Ioo.eventually_mem hp).mono fun _ h => cdf_quantile h)

end
end CollatzLocal.Narrow.Gauss
end
