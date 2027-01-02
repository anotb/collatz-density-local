module
public import FanSoloBase

/-!
# A sharp quadratic estimate for the log gap

For 0 ≤ ρ ≤ 1/2, the function ρ²G(x) − G'(ρ x)²/2 is convex and even.
The second derivative estimate reduces to (1+y²)(1−x²) ≤ (1−y²)³
with y = ρ x. At the origin the quadratic terms agree.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Solo
open Finset CurveAux
set_option maxHeartbeats 1800000
variable {ρ x z p h δ : ℝ}

private def loss (ρ x : ℝ) := ρ^2 * fanG x - (dG (ρ*x))^2/2
private def slope (ρ x : ℝ) := ρ^2 * dG x - ρ * dG (ρ*x)/(1-(ρ*x)^2)
private def bend (ρ x : ℝ) :=
  ρ^2 * (1/(1-x^2) - (1+2*(ρ*x)*dG (ρ*x))/(1-(ρ*x)^2)^2)

private theorem loss_deriv (hx : x ∈ Set.Ioo (-1:ℝ) 1) (hy : ρ*x ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt (loss ρ) (slope ρ x) x := by
  have h := ((dg_deriv _ hy).comp x ((hasDerivAt_id x).const_mul ρ))
  have ht := ((g_deriv x hx).const_mul (ρ^2)).sub ((h.pow 2).div_const 2)
  convert ht using 1
  · funext y
    dsimp [loss]
  · dsimp [slope]
    ring

private theorem slope_deriv (hx : x ∈ Set.Ioo (-1:ℝ) 1) (hy : ρ*x ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt (slope ρ) (bend ρ x) x := by
  have hf := (hasDerivAt_id x).const_mul ρ
  have h := ((dg_deriv _ hy).comp x hf).const_mul ρ
  have hg := (hasDerivAt_const x (1:ℝ)).sub (hf.pow 2)
  have hy0 := (sub_pos.mpr (square_lt _ hy)).ne'
  have ht := ((dg_deriv x hx).const_mul (ρ^2)).sub (h.div hg hy0)
  convert ht using 1
  · funext y
    dsimp [slope]
  · have hcancel (a b : ℝ) (hb : b ≠ 0) : a*(1/b*(a*1))*b = a^2 := by
      rw [mul_one, mul_assoc a, mul_right_comm (1/b), one_div, inv_mul_cancel₀ hb,one_mul,sq]
    change bend ρ x =
      ρ^2 * (1/(1-x^2)) -
        (ρ * (1/(1-(ρ*x)^2) * (ρ*1)) * (1-(ρ*x)^2) -
          ρ * dG (ρ*x) * (0-(2:ℕ)*(ρ*x)^(2-1:ℕ)*(ρ*1))) / (1-(ρ*x)^2)^2
    rw [hcancel ρ _ hy0,bend]
    ring

private theorem control {y : ℝ} (hx : x ∈ Set.Ioo (-1:ℝ) 1) (hy : y ∈ Set.Ioo (-1:ℝ) 1)
    (he : 4*y^2 ≤ x^2) :
    (1+2*y*dG y)/(1-y^2)^2 ≤ 1/(1-x^2) := by
  have hx0 := sub_pos.mpr (square_lt _ hx)
  have hy0 := sub_pos.mpr (square_lt _ hy)
  have h1 : 1+2*y*dG y ≤ (1+y^2)/(1-y^2) := by
    have h := (le_div_iff₀ hy0).mp (gap_prod hy)
    apply (le_div_iff₀ hy0).mpr
    linarith only [h]
  have h2 : (1+y^2)*(1-x^2) ≤ (1-y^2)^3 := by
    calc
      _ ≤ (1+y^2)*(1-4*y^2) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (by positivity)
      _ ≤ _ := by
        nlinarith only [sq_nonneg (y^2),mul_nonneg (sq_nonneg (y^2)) hy0.le]
  refine (div_le_div_of_nonneg_right h1 (sq_nonneg _)).trans ?_
  rw [div_div,div_le_div_iff₀ (by positivity) hx0]
  linarith only [h2]

private theorem loss_convex (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) :
    ConvexOn ℝ (Set.Icc (-1:ℝ) 1) (loss ρ) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := slope ρ)
    (f'' := bend ρ) (convex_Icc _ _)
  · apply ContinuousOn.sub
    · exact (continuous_const.mul curve_fanG_continuous).continuousOn
    · intro y hy
      have h := (dg_deriv (ρ*y) (scale_mem hρ hρ' hy)).comp y
        ((hasDerivAt_id y).const_mul ρ)
      exact ((h.pow 2).div_const 2).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (loss_deriv hy (scale_mem hρ hρ' ⟨hy.1.le,hy.2.le⟩)).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    exact (slope_deriv hy (scale_mem hρ hρ' ⟨hy.1.le,hy.2.le⟩)).hasDerivWithinAt
  · intro y hy
    rw [interior_Icc] at hy
    have h : 4*(ρ*y)^2 ≤ y^2 := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    exact mul_nonneg (sq_nonneg ρ)
      (sub_nonneg.mpr (control hy (scale_mem hρ hρ' ⟨hy.1.le,hy.2.le⟩) h))

theorem gap_square (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (hz : -1 ≤ z ∧ z ≤ 1) :
    (dG (ρ*z))^2/2 ≤ ρ^2 * fanG z := by
  have he : loss ρ (-z) = loss ρ z := by
    rw [loss,loss,mul_neg,curve_fanG_even,gap_neg,neg_sq]
  have h := (loss_convex hρ hρ').2 (show z ∈ Set.Icc (-1:ℝ) 1 from hz)
    (show -z ∈ Set.Icc (-1:ℝ) 1 from ⟨by linarith [hz.2],by linarith [hz.1]⟩)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have h0 : loss ρ 0 = 0 := by simp [loss,dG]
  simp only [smul_eq_mul,he,show 1/2 * z + 1/2 * (-z) = 0 by ring,h0] at h
  unfold loss at h
  linarith only [h]

theorem contract (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (hz : -1 ≤ z ∧ z ≤ 1) :
    fanG (ρ*z) ≤ ρ^2 * fanG z :=
  (ideal_square (scale_mem hρ hρ' hz)).trans (gap_square hρ hρ' hz)

#print axioms gap_square
#print axioms contract
end CollatzLocal.TritCube.Path.Fan.Solo
end
end
