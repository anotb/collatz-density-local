module
public import FanTideDefs
public import FanTideReadPrice
public import FanTideTaylorLog
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Bounds on the mask price under the iterated reverse law. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

private theorem average_nonneg (x : ℕ) (f : Bool → ℝ)
    (h : ∀ e, legal x e → 0 ≤ f e) :
    0 ≤ maskLaw x false * f false + maskLaw x true * f true := by
  have hmul (e : Bool) : 0 ≤ maskLaw x e * f e := by
    rcases (maskFair.nn x e).eq_or_lt with hz|hp
    · rw [←hz,zero_mul]
    exact mul_nonneg hp.le (h e (maskFair.action x e hp))
  exact add_nonneg (hmul false) (hmul true)

/-- Transfer any affine bound on the four powers and the logarithm to every age. -/
private theorem transfer (v a b c d t u : ℝ)
    (h : ∀ z : ℝ, |z| ≤ 1/2 →
      0 ≤ a + b*z + c*z^2 + d*z^3 + t*z^4 + u*Real.log (1+z*v))
    (j x : ℕ) (hx : x%3 ≠ 0) :
    0 ≤ a + b*moment 1 j x + c*moment 2 j x + d*moment 3 j x +
      t*moment 4 j x + u*price v j x := by
  induction j generalizing x with
  | zero =>
    have hs := average_nonneg x
      (fun e => a + b*edgeB x e + c*edgeB x e^2 + d*edgeB x e^3 +
        t*edgeB x e^4 + u*Real.log (1+edgeB x e*v))
      (fun _ he => h _ (Read.B_abs hx he))
    simp only [moment,price,Function.iterate_zero_apply,reward,normScore,pow_one]
    linarith only [hs,congrArg (fun q : ℝ => a*q) (maskFair.total x)]
  | succ j ih =>
    have hs := average_nonneg x
      (fun e => a + b*moment 1 j (move x e) + c*moment 2 j (move x e) +
        d*moment 3 j (move x e) + t*moment 4 j (move x e) + u*price v j (move x e))
      (fun _ he => ih _ (next_unit hx he))
    simp only [moment,price,Function.iterate_succ_apply',Solo.step] at hs ⊢
    linarith only [hs,congrArg (fun q : ℝ => a*q) (maskFair.total x)]

theorem moment_sq_le_four (j x : ℕ) (hx : x%3 ≠ 0) :
    (moment 2 j x)^2 ≤ moment 4 j x := by
  let r := moment 2 j x
  have h := transfer 0 (r^2) 0 (-2*r) 0 1 0 (by
    intro z _
    linarith only [sq_nonneg (z^2-r)]) j x hx
  dsimp only [r] at h
  linarith only [h]

private theorem arg_bound {v z : ℝ} (hv : |v| ≤ 1) (hz : |z| ≤ 1/2) :
    |z*v| ≤ 1/2 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans hz

theorem price_taylor {v : ℝ} (hv : |v| ≤ 1) (j x : ℕ) (hx : x%3 ≠ 0) :
    price v j x ≤ moment 1 j x*v - moment 2 j x*v^2/2 +
      moment 3 j x*v^3/3 - (moment 2 j x)^2*v^4/6 := by
  have h := transfer v 0 v (-(v^2)/2) (v^3/3) (-(v^4)/6) (-1) (by
    intro z hz
    linarith only [log_quartic (arg_bound hv hz)]) j x hx
  have h4 := mul_le_mul_of_nonneg_right (moment_sq_le_four j x hx)
    (show 0 ≤ v^4 by positivity)
  linarith only [h,h4]

theorem price_linear {v : ℝ} (hv : |v| ≤ 1) (j x : ℕ) (hx : x%3 ≠ 0) :
    price v j x ≤ moment 1 j x * v := by
  have h := transfer v 0 v 0 0 0 (-1) (by
    intro z hz
    have hp : 0 < 1+z*v := by linarith [(abs_le.mp (arg_bound hv hz)).1]
    linarith only [Real.log_le_sub_one_of_pos hp]) j x hx
  linarith only [h]

theorem price_lower {v : ℝ} (hv : |v| ≤ 1) (j x : ℕ) (hx : x%3 ≠ 0) :
    -(1:ℝ) ≤ price v j x := by
  have h := transfer v 1 0 0 0 0 1 (by
    intro z hz
    have hlo := (abs_le.mp (arg_bound hv hz)).1
    have hp : 0 < 1+z*v := by linarith
    have hb : (1+z*v)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
    linarith only [Real.one_sub_inv_le_log_of_pos hp,hb]) j x hx
  linarith only [h]

theorem moment_one_abs (j x : ℕ) (hx : x%3 ≠ 0) :
    |moment 1 j x| ≤ 1/2 := by
  have h1 := transfer 0 (1/2) 1 0 0 0 0 (by
    intro z hz
    linarith only [(abs_le.mp hz).1]) j x hx
  have h2 := transfer 0 (1/2) (-1) 0 0 0 0 (by
    intro z hz
    linarith only [(abs_le.mp hz).2]) j x hx
  exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

#print axioms price_taylor
#print axioms price_linear
#print axioms price_lower
#print axioms moment_one_abs
#print axioms moment_sq_le_four
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
