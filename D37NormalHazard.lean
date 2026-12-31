module
public import Level.Five.GateNarrowMills
public import Level.Five.GateNarrowProfileInterval
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The logarithmic derivative of the normal cdf is log-concave.
Consequently the loss for a fixed slope takes its maximum at an endpoint
of every quantile interval. Only the left and right endpoints need tests.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Normal
open CollatzLocal.Narrow.Gauss Set Filter Real
open scoped Topology
set_option maxHeartbeats 900000

def reverseHazard (x : ℝ) : ℝ := pdf x / cdf x
def loss (c g x : ℝ) : ℝ := (1 - g) * log (cdf x) - log (cdf (x+c))
def ratio (c x : ℝ) : ℝ := cdf (x+c) / cdf x

private def gap (x : ℝ) := cdf x ^ 2 - x * pdf x * cdf x - pdf x ^ 2

private theorem gap_deriv (x : ℝ) :
    HasDerivAt gap (pdf x * ((x^2+1) * cdf x + x * pdf x)) x := by
  unfold gap
  convert! (((cdf_deriv x).fun_pow 2).fun_sub
    (((hasDerivAt_id' x).fun_mul (pdf_deriv x)).fun_mul (cdf_deriv x))).fun_sub
    ((pdf_deriv x).fun_pow 2) using 1
  norm_num
  ring

private theorem gap_mono : Monotone gap := by
  apply monotone_of_deriv_nonneg (fun x => (gap_deriv x).differentiableAt)
  intro x
  rw [(gap_deriv x).deriv]
  refine mul_nonneg (pdf_pos x).le ?_
  rcases le_or_gt 0 x with hx | hx
  · exact add_nonneg (mul_nonneg (by positivity) (cdf_pos x).le)
      (mul_nonneg hx (pdf_pos x).le)
  have h := (mills_bounds (neg_pos.mpr hx)).1
  rw [mills, neg_neg, pdf_neg, neg_sq, div_le_div_iff₀ (by positivity) (pdf_pos x)] at h
  linarith only [h]

private theorem pdf_atBot : Tendsto pdf atBot (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => -(t ^ 2) / 2) atBot atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [eventually_le_atBot b, eventually_le_atBot (-2 : ℝ)] with t ht ht'
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show t ≤ 0 by linarith)
      (show t + 2 ≤ 0 by linarith)]
  have ht := (Real.tendsto_exp_atBot.comp h).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  rw [mul_zero] at ht
  exact (funext pdf_eq).symm ▸ ht

private theorem gap_nonneg (x : ℝ) : 0 ≤ gap x := by
  have h : Tendsto (fun t => -(pdf t ^ 2)) atBot (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), neg_zero] using (pdf_atBot.pow 2).neg
  apply le_of_tendsto h
  filter_upwards [eventually_le_atBot x, eventually_le_atBot (0 : ℝ)] with y hy hy'
  refine le_trans ?_ (gap_mono hy)
  have ht : y * pdf y * cdf y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hy' (pdf_pos y).le) (cdf_pos y).le
  unfold gap
  linarith only [ht, sq_nonneg (cdf y)]

theorem rh_pos (x : ℝ) : 0 < reverseHazard x := div_pos (pdf_pos x) (cdf_pos x)

theorem rh_deriv (x : ℝ) :
    HasDerivAt reverseHazard (-(x + reverseHazard x) * reverseHazard x) x := by
  unfold reverseHazard
  convert! (pdf_deriv x).fun_div (cdf_deriv x) (cdf_pos x).ne' using 1
  have := cdf_pos x
  field_simp
  ring

private theorem speed_nonneg (x : ℝ) : 0 ≤ x + reverseHazard x := by
  rcases le_or_gt 0 x with hx | hx
  · exact add_nonneg hx (rh_pos x).le
  have h := (mills_bounds (neg_pos.mpr hx)).2
  rw [mills, neg_neg, pdf_neg, div_le_div_iff₀ (pdf_pos x) (neg_pos.mpr hx)] at h
  rw [reverseHazard, ← neg_le_iff_add_nonneg', le_div_iff₀ (cdf_pos x)]
  linarith only [h]

theorem speed_mono : Monotone (fun x => x + reverseHazard x) := by
  have hd (x : ℝ) := (hasDerivAt_id' x).fun_add (rh_deriv x)
  apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
  intro x
  rw [(hd x).deriv]
  have h := gap_nonneg x
  unfold gap at h
  unfold reverseHazard
  have := cdf_pos x
  field_simp
  linarith only [h]

theorem rh_anti : Antitone reverseHazard := by
  apply antitone_of_deriv_nonpos (fun x => (rh_deriv x).differentiableAt)
  intro x
  rw [(rh_deriv x).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (speed_nonneg x)) (rh_pos x).le

private theorem translated {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (c x : ℝ) : HasDerivAt (fun t => f (t+c)) (g (x+c)) x := by
  simpa only [Function.comp_def, mul_one] using
    (hd (x+c)).comp x ((hasDerivAt_id' x).add_const c)

theorem log_cdf_deriv (x : ℝ) : HasDerivAt (fun t => log (cdf t)) (reverseHazard x) x :=
  (cdf_deriv x).log (cdf_pos x).ne'

theorem ratio_anti {c : ℝ} (hc : 0 ≤ c) : Antitone (ratio c) := by
  have hd (x : ℝ) := (translated log_cdf_deriv c x).fun_sub (log_cdf_deriv x)
  have ha : Antitone (fun x => log (cdf (x+c)) - log (cdf x)) := by
    apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv, sub_nonpos]
    exact rh_anti (le_add_of_nonneg_right hc)
  intro x y hxy
  unfold ratio
  rw [← Real.log_le_log_iff (div_pos (cdf_pos _) (cdf_pos _)) (div_pos (cdf_pos _) (cdf_pos _)),
    Real.log_div (cdf_pos _).ne' (cdf_pos _).ne', Real.log_div (cdf_pos _).ne' (cdf_pos _).ne']
  exact ha hxy

theorem one_le_ratio {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 1 ≤ ratio c x :=
  (one_le_div (cdf_pos x)).mpr (cdf_strict.monotone (le_add_of_nonneg_right hc))

private theorem rh_log_deriv (x : ℝ) :
    HasDerivAt (fun t => log (reverseHazard t)) (-(x + reverseHazard x)) x := by
  simpa only [mul_div_cancel_right₀ _ (rh_pos x).ne'] using
    (rh_deriv x).log (rh_pos x).ne'

private theorem rh_ratio_anti {c : ℝ} (hc : 0 ≤ c) :
    Antitone (fun x => reverseHazard (x+c) / reverseHazard x) := by
  have hd (x : ℝ) := (translated rh_log_deriv c x).fun_sub (rh_log_deriv x)
  have ha : Antitone (fun x => log (reverseHazard (x+c)) - log (reverseHazard x)) := by
    apply antitone_of_deriv_nonpos (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv, sub_nonpos, neg_le_neg_iff]
    exact speed_mono (le_add_of_nonneg_right hc)
  intro x y hxy
  dsimp
  rw [← Real.log_le_log_iff (div_pos (rh_pos _) (rh_pos _)) (div_pos (rh_pos _) (rh_pos _)),
    Real.log_div (rh_pos _).ne' (rh_pos _).ne', Real.log_div (rh_pos _).ne' (rh_pos _).ne']
  exact ha hxy

theorem loss_deriv (c g x : ℝ) :
    HasDerivAt (loss c g) ((1-g)*reverseHazard x - reverseHazard (x+c)) x :=
  ((log_cdf_deriv x).const_mul (1-g)).fun_sub (translated log_cdf_deriv c x)

theorem loss_split {c : ℝ} (hc : 0 ≤ c) (g x : ℝ) :
    (∀ y ≤ x, loss c g x ≤ loss c g y) ∨ (∀ y ≥ x, loss c g x ≤ loss c g y) := by
  have hd : Differentiable ℝ (loss c g) := fun y => (loss_deriv c g y).differentiableAt
  have ha := rh_ratio_anti hc
  rcases le_total (1-g) (reverseHazard (x+c) / reverseHazard x) with ht | ht
  · left
    have hi : AntitoneOn (loss c g) (Iic x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) hd.continuous.continuousOn hd.differentiableOn
      intro y hy
      rw [(loss_deriv c g y).deriv, sub_nonpos]
      exact (le_div_iff₀ (rh_pos y)).mp (ht.trans (ha (show y ≤ x from mem_Iic.mp (interior_subset hy))))
    exact fun y hy => hi hy le_rfl hy
  · right
    have hi : MonotoneOn (loss c g) (Ici x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
      intro y hy
      rw [(loss_deriv c g y).deriv, sub_nonneg]
      exact (div_le_iff₀ (rh_pos y)).mp ((ha (show x ≤ y from mem_Ici.mp (interior_subset hy))).trans ht)
    exact fun y hy => hi le_rfl hy hy

theorem loss_start {c g a x : ℝ} (hc : 0 ≤ c) (h : loss c g a ≤ 0) (ha : a ≤ x) :
    loss c g x ≤ 0 := by
  rcases loss_split hc g x with h' | h'
  · exact (h' _ ha).trans h
  have ht : Tendsto (loss c g) atTop (𝓝 0) := by
    have h₁ := cdf_atTop.log (by norm_num : (1:ℝ) ≠ 0)
    have h₂ := h₁.comp (tendsto_atTop_add_const_right atTop c tendsto_id)
    change Tendsto (fun t => (1-g)*log (cdf t) - log (cdf (t+c))) atTop (𝓝 0)
    simpa only [Function.comp_def, id_eq, Real.log_one, mul_zero, sub_zero] using
      (h₁.const_mul (1-g)).sub h₂
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop x] with y hy
  exact h' y hy

#print axioms speed_mono
#print axioms ratio_anti
#print axioms loss_split
#print axioms loss_start
end CollatzLocal.Narrow.DensityRoute.Port.Normal
end
end
