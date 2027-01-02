module
public import FanTideRootCheck
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integer budget for the likelihood tail

One fixed comparison of powers buys a slope of 59/540. A multiplier
C of the moment bound leaves probability at most 1/C. A further b bits
buy an exceptional terminal probability at most 2^(-b).
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 150000

private theorem slope : ((2:ℝ)*(9498499/10000000)^12)^540 ≤ 2^59 := by
  rw [mul_pow,← pow_mul,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel :
    (2:ℕ)^540 * 9498499^(12*540) ≤ 2^59 * 10000000^(12*540))

private theorem rate {t n F : ℕ} (hf : 59*t+540*n ≤ 540*F) :
    ((2:ℝ)*(9498499/10000000)^12)^t * 2^n ≤ 2^F := by
  apply le_of_pow_le_pow_left₀ (by decide : 540 ≠ 0) (by positivity)
  rw [mul_pow,← pow_mul,Nat.mul_comm t 540,pow_mul]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) slope t)
    (by positivity)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem regroup (u v : ℝ) (t b : ℕ) :
    6 * 2^t * (u^t*v)^12 * 2^b = (2*u^12)^t * (6*2^b * v^12) := by
  rw [mul_pow,mul_pow,← pow_mul,Nat.mul_comm t 12,pow_mul]
  ring

theorem likelihood_scale {t b C n F : ℕ}
    (hc : 6*(2:ℕ)^b*(1343*C)^12 ≤ 2^n * 1000^12)
    (hf : 59*t+540*n ≤ 540*F) :
    6 * (2:ℝ)^t * ((9498499/10000000)^t * (1343/1000) * C)^12 ≤ 2^F / 2^b := by
  have he : 6*(2:ℝ)^b*(1343/1000*C)^12 ≤ 2^n := by
    rw [div_mul_eq_mul_div,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact_mod_cast hc
  rw [le_div_iff₀ (by positivity),mul_assoc ((9498499/10000000:ℝ)^t),regroup]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (rate hf)

theorem likelihood_price {x t m k F b n C : ℕ} {B : Finset ℕ} {a K : ℝ}
    (hx : x%3 ≠ 0) (ha : 1 ≤ a) (hC : 1 ≤ C)
    (hc : 6*(2:ℕ)^b*(1343*C)^12 ≤ 2^n*1000^12)
    (hf : 59*t+540*n ≤ 540*F)
    (hk : mean maskLaw x t (fun w => a^(rank w)) ≤ K)
    (hg : gain x t m k B ≤ 1/2^F) :
    mean maskLaw x t (fun w => miss m B (x,w)) ≤ K/a^(k+1) + 1/C + 1/2^b := by
  have hpos : 0 < (C:ℝ) := by exact_mod_cast (show 0 < C from hC)
  have ht : (0:ℝ) < (9498499/10000000)^t * (1343/1000) * C := by positivity
  refine (likelihood hx ha ht (likelihood_scale hc hf) hk hg).trans_eq ?_
  congr 1
  · congr 1
    field_simp
  · field_simp

#print axioms likelihood_scale
#print axioms likelihood_price
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
