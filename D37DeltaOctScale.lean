module

public import D37DeltaOctBase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common scale for the lift by three binary digits. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
open Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def rate : ℝ := 1.118
def score (k : ℕ) : ℝ := k + 0.118 * ((k-2:ℕ):ℝ)
def scale (m : ℕ) : ℝ := m + 20 + 3 * log (((m:ℝ)+14)/68)
def gear (m : ℕ) : ℝ := Real.sqrt (4/scale m)

theorem rate_pos : 0 < rate := by unfold rate; norm_num

theorem score_nonneg (k : ℕ) : 0 ≤ score k := by unfold score; positivity

theorem crit {k : ℕ} (hk : k ≤ 10) : score k ≤ 1.095*k := by
  unfold score
  rcases le_or_gt k 2 with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    linarith only [Nat.cast_nonneg (α:=ℝ) k]
  rw [Nat.cast_sub (by omega)]
  push_cast
  linarith only [show (k:ℝ) ≤ 10 by exact_mod_cast hk]

theorem price_move {k j : ℕ} (hj : j ≤ k) : score k - (j:ℝ)*rate ≤ score (k-j) := by
  have hc : (((k-2:ℕ):ℝ)) ≤ (((k-j-2:ℕ):ℝ)) + j := by exact_mod_cast (show k-2 ≤ k-j-2+j by omega)
  unfold score rate
  rw [Nat.cast_sub hj]
  linarith only [hc]

theorem scale_floor {m : ℕ} (hm : 54 ≤ m) : (m:ℝ)+20 ≤ scale m := by
  have h : (54:ℝ) ≤ m := by exact_mod_cast hm
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (Real.log_nonneg (by linarith only [h])))

theorem scale_pos {m : ℕ} (hm : 54 ≤ m) : 0 < scale m :=
  lt_of_lt_of_le (by positivity) (scale_floor hm)

theorem gear_pos {m : ℕ} (hm : 54 ≤ m) : 0 < gear m :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (scale_pos hm))

theorem gear_sq {m : ℕ} (hm : 54 ≤ m) : gear m ^ 2 = 4/scale m :=
  Real.sq_sqrt (div_nonneg (by norm_num) (scale_pos hm).le)

theorem advance (m : ℕ) : scale m + 3 + 9/((m:ℝ)+17) ≤ scale (m+3) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+14)/(m+17) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have he : ((m:ℝ)+14)/(m+17)-1 = -3/(m+17) := by field_simp; ring
  rw [he,neg_div] at h
  unfold scale
  push_cast
  rw [show (m:ℝ)+3+14=m+17 by ring,Real.log_div (by positivity) (by norm_num),
    Real.log_div (by positivity) (by norm_num)]
  rw [show 9/((m:ℝ)+17) = 3*(3/(m+17)) by ring]
  linarith only [h]

theorem step {m : ℕ} (hm : 54 ≤ m) :
    (gear (m+3) / gear m)^2 ≤ 1 - 0.60*(rate * gear m)^2 := by
  have hh : 9 ≤ (scale m - 3) * (9/((m:ℝ)+17)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [scale_floor hm]
  have h := mul_le_mul_of_nonneg_left (advance m)
    (show 0 ≤ scale m - 3 by linarith [scale_floor hm, Nat.cast_nonneg (α:=ℝ) m])
  have h₁ := scale_pos hm
  have h₂ := scale_pos (show 54 ≤ m+3 by omega)
  rw [div_pow,mul_pow,gear_sq hm,gear_sq (by omega)]
  unfold rate
  field_simp
  linarith only [hh,h,h₂]

theorem guard {m k : ℕ} (hm : 54 ≤ m) (hk : k ≤ 10) :
    (rate*gear m)^2 ≤ 1/10 ∧ (score k * gear m) * (rate * gear m) ≤ 2/3 := by
  have h₁ := scale_pos hm
  have h₂ : (54:ℝ) ≤ m := by exact_mod_cast hm
  have h₃ : (k:ℝ) ≤ 10 := by exact_mod_cast hk
  have h₄ := crit hk
  rw [mul_pow,mul_mul_mul_comm (score k),← sq,gear_sq hm]
  unfold rate
  constructor <;> field_simp <;> linarith only [scale_floor hm,h₂,h₃,h₄]

theorem small_den {m : ℕ} (hm : m ≤ 56) : 1.095^2 * Sharp.den m ≤ (m:ℝ)+20 := by
  have hh : (m:ℝ) ≤ 56 := by exact_mod_cast hm
  have hl := Real.log_le_log (by positivity : (0:ℝ)<m+1)
    (show (m:ℝ)+1 ≤ 2^6 by linarith only [hh])
  rw [Real.log_pow] at hl
  norm_num at hl
  unfold Sharp.den
  linarith only [hh,hl,Real.log_two_lt_d9]

theorem base_den {m : ℕ} (hm : m ≤ 960) : Sharp.den m ≤ (m:ℝ)+10 := by
  have hh : (m:ℝ) ≤ 960 := by exact_mod_cast hm
  have hl := Real.log_le_log (by positivity : (0:ℝ)<m+1)
    (show (m:ℝ)+1 ≤ 2^10 by linarith only [hh])
  rw [Real.log_pow] at hl
  norm_num at hl
  unfold Sharp.den
  linarith only [hl,Real.log_two_lt_d9]

theorem scale_bound {m : ℕ} (hm : m ≤ 960) : scale m ≤ (m:ℝ)+29 := by
  have hh : (m:ℝ) ≤ 960 := by exact_mod_cast hm
  have hl := Real.log_le_log (by positivity : (0:ℝ)<(m+14)/68)
    (show ((m:ℝ)+14)/68 ≤ 2^4 by linarith only [hh])
  rw [Real.log_pow] at hl
  norm_num at hl
  unfold scale
  linarith only [hl,Real.log_two_lt_d9]

#print axioms step
#print axioms guard
#print axioms scale_bound
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct
end
end
