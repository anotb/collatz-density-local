module
public import FanCash
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A set of uniform estimates for a fixed trit comparison. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

namespace Cash

set_option exponentiation.threshold 600000

theorem lg_le {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_nonneg (by norm_num))

theorem power_lg {x : ℝ} {i j : ℕ} (hx : 0 < x) (h : x^i ≤ 2^j) :
    (i:ℝ)*lg x ≤ j := by
  have hb := lg_le (pow_pos hx i) h
  rwa [lg_pow,lg_pow,lg_two,mul_one] at hb

theorem wCost (x y : ℕ) (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) :
    lg (maskW y / maskW x) ≤ 8/10 := by
  have h := (div_le_iff₀ (maskW_pos x hx)).mpr (maskW_ratio x y hx)
  have hu := power_lg (x:=maskW y / maskW x) (i:=5) (j:=4)
    (div_pos (maskW_pos _ hy) (maskW_pos _ hx))
    ((pow_le_pow_left₀ (div_pos (maskW_pos _ hy) (maskW_pos _ hx)).le h 5).trans (by norm_num))
  norm_num at hu
  linarith only [hu]

theorem lg3_cost : lg 3 ≤ 1585/1000 := by
  have h : (3:ℝ)^1000 ≤ 2^1585 := by exact_mod_cast (by decide +kernel : (3:ℕ)^1000 ≤ 2^1585)
  have hb := power_lg (by norm_num) h
  norm_num at hb
  linarith only [hb]

theorem prior_cap : lg (((1014/1000:ℝ)+1)/(1014/1000-1)*(253/100)) ≤ 86/10 := by
  have h := power_lg (x:=((1014/1000:ℝ)+1)/(1014/1000-1)*(253/100)) (i:=10) (j:=86)
    (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem volume_price (l t : ℕ) (h : (2:ℕ)^11 * 3^(5*l) ≤ 3^5*2^(5*t)) :
    fixedFee l t ≤ -12/10 := by
  have hr : (2:ℝ)^11 * 3^(5*l) ≤ 3^5 * 2^(5*t) := by exact_mod_cast h
  have hu := lg_le (by positivity) hr
  rw [lg_mul (by positivity) (by positivity),lg_mul (by positivity) (by positivity)] at hu
  simp only [lg_pow,lg_two,Nat.cast_mul,Nat.cast_ofNat] at hu
  rw [fixedFee]
  linarith only [hu]

theorem timing {l t u : ℕ} (h : 2^t * 100 ≤ u * 3^l) :
    (2:ℝ)^t / 3^l ≤ u/100 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

theorem scale {t F z d : ℕ} (h : 2*2^t*z^22*4096 ≤ 2^F*(2^d)^22) :
    2*(2:ℝ)^t*((z:ℝ)/2^d)^22 ≤ 2^F/4096 := by
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

end Cash
#print axioms Cash.volume_price
#print axioms Cash.scale
#print axioms Cash.wCost
end CollatzLocal.TritCube.Path.Fan
end
end
