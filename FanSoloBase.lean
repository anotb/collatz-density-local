module
public import FanCurveJensen

/-!
# Binary entropy and the log gap

Write dG for the half gap of the two logarithms. Its square directly
controls the ideal entropy and also the perturbation due to the mask.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Solo
open Finset CurveAux
set_option maxHeartbeats 1800000
variable {ρ x z p h δ : ℝ}

theorem gap_neg (x : ℝ) : dG (-x) = -dG x := by
  rw [dG,dG,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem scale_abs (hρ : 0 ≤ ρ) (hz : -1 ≤ z ∧ z ≤ 1) : |ρ*z| ≤ ρ := by
  rw [abs_mul,abs_of_nonneg hρ]
  exact mul_le_of_le_one_right hρ (abs_le.mpr hz)

theorem scale_mem (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (hz : -1 ≤ z ∧ z ≤ 1) :
    ρ*z ∈ Set.Ioo (-1:ℝ) 1 :=
  abs_lt.mp ((scale_abs hρ hz).trans_lt (by linarith))

private theorem log_series (hx : 0 ≤ x) (hh : x < 1) (n : ℕ) :
    dG x ≤ (∑ i ∈ range n, x^(2*i+1) / ((2:ℝ)*i+1)) + x^(2*n+1)/(1-x^2) := by
  have hs := Real.log_div_le_sum_range_add hx hh n
  rw [Real.log_div (by positivity) (by linarith),one_div] at hs
  convert hs using 1
  unfold dG
  ring

private theorem gap_pos (hx : 0 ≤ x) (hh : x < 1) : 0 ≤ dG x := by
  unfold dG
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))) (by norm_num)

private theorem prod_bound (hx : 0 ≤ x) (hh : x < 1) :
    x*dG x ≤ x^2/(1-x^2) := by
  have h := log_series hx hh 0
  simp only [sum_range_zero,zero_add,mul_zero,pow_one] at h
  have hm := mul_le_mul_of_nonneg_left h hx
  rw [← mul_div_assoc, ← sq] at hm
  exact hm

theorem gap_prod (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    x*dG x ≤ x^2/(1-x^2) := by
  rcases le_total 0 x with h|h
  · exact prod_bound h hx.2
  simpa only [gap_neg,neg_mul_neg,neg_sq] using
    prod_bound (neg_nonneg.mpr h) (by linarith [hx.1])

private theorem endpoint (hx : 0 ≤ x) (hh : x ≤ 1/2) : dG x ≤ 1.10*x := by
  have h := log_series hx (by linarith) 5
  have hpow (n : ℕ) : x^(2*n+1) ≤ x*(1/2:ℝ)^(2*n) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hh _) hx
  have hd : (3:ℝ)/4 ≤ 1-x^2 := by nlinarith
  calc
    _ ≤ _ := h
    _ ≤ (∑ i ∈ range 5, x*(1/2:ℝ)^(2*i) / ((2:ℝ)*i+1)) +
          x*(1/2:ℝ)^(2*5)/(3/4) := by
      apply add_le_add
      · exact sum_le_sum (fun i _ => div_le_div_of_nonneg_right (hpow i) (by positivity))
      · exact div_le_div₀ (by positivity) (hpow 5) (by norm_num) hd
    _ ≤ _ := by norm_num [sum_range_succ]; linarith

theorem gap_small (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (hz : -1 ≤ z ∧ z ≤ 1) :
    |dG (ρ*z)| ≤ 1.10*ρ := by
  have hh := scale_abs hρ hz
  have h := (endpoint (abs_nonneg _) (hh.trans hρ')).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))
  have hpos := gap_pos (abs_nonneg _) (hh.trans_lt (by linarith : ρ < 1))
  rcases le_total 0 (ρ*z) with hp|hp
  · rw [abs_of_nonneg hp] at h hpos
    rwa [abs_of_nonneg hpos]
  rw [abs_of_nonpos hp,gap_neg] at h hpos
  rwa [abs_of_nonpos (neg_nonneg.mp hpos)]

theorem ideal_square (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
    fanG x ≤ (dG x)^2/2 := by
  have hs := Real.log_le_sub_one_of_pos (show 0 < (1+x)*(1-x) from
    mul_pos (by linarith [hx.1]) (by linarith [hx.2]))
  rw [Real.log_mul (by linarith [hx.1]) (by linarith [hx.2])] at hs
  have he : fanG x = x * dG x + (Real.log (1+x) + Real.log (1-x)) / 2 := by
    unfold fanG dG
    ring
  rw [he]
  nlinarith only [hs,sq_nonneg (dG x - x)]

#print axioms gap_small
#print axioms gap_prod
#print axioms ideal_square
end CollatzLocal.TritCube.Path.Fan.Solo
end
end
