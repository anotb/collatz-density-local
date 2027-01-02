module
public import FanGaleDefs
public import FanTideScalarBase
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The entropy of an exponentially tilted sign cancels the logarithmic
normalizer in the stake. The identity holds for every finite real tilt. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
set_option maxHeartbeats 1800000

variable {L : ℝ}

private theorem entropy_tilt (w : ℝ) :
    ∃ v : ℝ, |v| ≤ 1 ∧ entropyBit v = w*v - Real.log (Real.cosh w) := by
  let v := Real.exp w / Real.cosh w - 1
  have hc := Real.cosh_pos w
  have hp : 1+v = Real.exp w / Real.cosh w := by unfold v; ring
  have hn : 1-v = Real.exp (-w) / Real.cosh w := by
    unfold v
    field_simp
    rw [Real.cosh_eq]
    ring
  have hv : |v| ≤ 1 := by
    have h₁ : 0 < 1+v := by rw [hp]; exact div_pos (Real.exp_pos _) hc
    have h₂ : 0 < 1-v := by rw [hn]; exact div_pos (Real.exp_pos _) hc
    exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have lp : Real.log (1+v) = w - Real.log (Real.cosh w) := by
    rw [hp,Real.log_div (Real.exp_pos _).ne' hc.ne',Real.log_exp]
  have ln : Real.log (1-v) = -w - Real.log (Real.cosh w) := by
    rw [hn,Real.log_div (Real.exp_pos _).ne' hc.ne',Real.log_exp]
  exact ⟨v,hv,by rw [entropyBit,lp,ln]; ring⟩

theorem tilt_le {s c e d h fee z M : ℝ} {u : Bool}
    (hs : Scalar.Holds s c e d h L fee) (hz : |z| ≤ 1)
    (hm : |M| ≤ d) (hl : 0 < L) :
    s*z^2+c*z^4+e*|z|^3 + Look.sg u * z * M ≤ h*entropyBit z + fee +
      L * (Look.sg u * z * M / L - Real.log (Real.cosh (z*M/L))) := by
  obtain ⟨v,hv,he⟩ := entropy_tilt (z*M/L)
  have hv₁ : z*M*v ≤ d * |z| * |v| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,mul_comm |z|]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (abs_nonneg _)) (abs_nonneg _)
  have hv₂ : L*entropyBit v = z*M*v - L*Real.log (Real.cosh (z*M/L)) := by
    rw [he,mul_sub,← mul_assoc,mul_div_cancel₀ _ hl.ne']
  rw [mul_sub L, mul_div_cancel₀ _ hl.ne']
  linarith only [hs z v hz hv,hv₁,hv₂]

private theorem affine_mean (x J : ℕ) (a b : ℝ) (f : List Bool → ℝ) :
    mean maskLaw x J (fun w => a + b*f w) = a + b*mean maskLaw x J f := by
  have hu : ∑ w ∈ words J, prob maskLaw x w = 1 := by
    simpa only [mean,mul_one] using mean_one maskFair x J
  rw [mean,mean,show a + b*(∑ w ∈ words J, prob maskLaw x w * f w) =
      (∑ w ∈ words J, prob maskLaw x w)*a + b*(∑ w ∈ words J, prob maskLaw x w * f w)
      by rw [hu,one_mul],sum_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The auxiliary path may be observed through any bounded function of its view. -/
theorem tilt_mean {s c e d h fee : ℝ} {M : View → ℝ}
    (A : Finset ℕ) (r : ℕ → ℕ) (R J i x : ℕ)
    (hs : Scalar.Holds s c e d h L fee) (hl : 0 < L) (hM : ∀ v, |M v| ≤ d) :
    let z := bias A r i (r x%2^i)
    s*z^2 + c*z^4 + e*|z|^3 +
      Read.signedBias A r x i * mean maskLaw x J (fun w => M (view R (x,w))) ≤
      h*entropyBit z + fee +
        L * mean maskLaw x J (fun w => stake A r i L (M (view R (x,w))) x) := by
  dsimp only
  rw [← affine_mean,← affine_mean]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
    (tilt_le (u:=digit (r x) i) hs (abs_le.mpr (bias_bounds _ _ _ _))
      (hM (view R (x,w))) hl) (prob_nn maskFair x w)

#print axioms tilt_le
#print axioms tilt_mean
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
