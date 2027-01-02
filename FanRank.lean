module
public import FanRankData
public import FanMask
public import FanPrior
public import FanMomentBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four exponential moments and the normalized numerator under the mask.
The same integer rows apply to every horizon and every unit lift. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace RankCert

private theorem real_row {a b R A B W s z p : ℕ} (hb : 0 < b)
    (h : 10000000000 * (A * (b*s) + B * (0+a*z)) ≤ R*b * (W*p)) :
    (A:ℝ) * s + (B:ℝ) * (((a:ℝ)/b) * z) ≤ ((R:ℝ)/10000000000) * p * W := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hh : (10000000000:ℝ) * (A * ((b:ℝ)*s) + B * ((a:ℝ)*z)) ≤
      (R:ℝ) * b * ((W:ℝ)*p) := by
    rw [Nat.zero_add] at h
    exact_mod_cast h
  field_simp
  linarith only [hh]

theorem power {P : ℕ → ℕ} {a b R U : ℕ} (hb : 0 < b)
    (hv : Bounds P 1099511627776 U b a 0 10000000000 (R*b))
    (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun u => ((a:ℝ)/b)^(rank u)) ≤
      ((R:ℝ)/10000000000)^t * ((U:ℝ)/1099511627776) := by
  have hl (y : ℕ) (hy : y%3 ≠ 0) : (1099511627776:ℝ) ≤ (P y:ℝ) := by
    exact_mod_cast (hv y hy).1
  have he := mean_rank_le maskFair ((a:ℝ)/b) (fun y => (P y:ℝ))
      1099511627776 ((R:ℝ)/10000000000) (by positivity) (by positivity) (by positivity) hl
      (by
        intro y hy
        rw [maskLaw_expect_le y hy,maskA_mod,maskB_mod]
        exact real_row hb (hv y hy).2.2)
      x t hx
  have hu : (P x:ℝ) ≤ U := by exact_mod_cast (hv x hx).2.1
  rw [mul_div_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hu (by positivity)) (by positivity))

private theorem real_shift {A B W s z p : ℕ}
    (h : 1 * (A * (1*s) + B * (1099511627776+3*z)) ≤ 2 * (W*p)) :
    (A:ℝ) * ((s:ℝ)/1099511627776/2) +
      (B:ℝ) * (1/2 + 3*((z:ℝ)/1099511627776)/2) ≤ (p:ℝ)/1099511627776 * W := by
  have hh : (A:ℝ) * s + (B:ℝ) * (1099511627776 + 3*(z:ℝ)) ≤ 2*((W:ℝ)*p) := by
    simp only [one_mul] at h
    exact_mod_cast h
  linarith only [hh]

theorem shift {P : ℕ → ℕ} {U : ℕ}
    (hv : Bounds P 0 U 1 3 1099511627776 1 2)
    (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun u => (num u : ℝ)/2^t) ≤ (U:ℝ)/1099511627776 := by
  have hu : (P x:ℝ) ≤ U := by exact_mod_cast (hv x hx).2.1
  refine le_trans (mean_num_le maskFair (fun y => (P y:ℝ)/1099511627776)
    (fun _ _ => by positivity) ?_ x t hx) (div_le_div_of_nonneg_right hu (by positivity))
  intro y hy
  rw [maskLaw_expect_le y hy,maskA_mod,maskB_mod]
  exact real_shift (hv y hy).2.2

end RankCert

theorem mask_rank_upper (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun u => (10718/10000:ℝ)^(rank u)) ≤
      (10109328494/10000000000:ℝ)^t * (1154928672823/1099511627776) := by
  simpa only [Nat.cast_ofNat] using RankCert.power (R:=10109328494) (b:=10000)
    (by decide) RankCert.upperBounds x t hx

theorem mask_rank_excess (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun u => (21/20:ℝ)^(rank u)) ≤
      (10076124174/10000000000:ℝ)^t * (1137616992240/1099511627776) := by
  rw [show (21/20:ℝ) = 10500/10000 by norm_num]
  simpa only [Nat.cast_ofNat] using RankCert.power (R:=10076124174) (b:=10000)
    (by decide) RankCert.excessBounds x t hx

theorem mask_rank_right (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun u => (1014/1000:ℝ)^(rank u)) ≤
      (10021310617/10000000000:ℝ)^t * (1109961689556/1099511627776) := by
  simpa only [Nat.cast_ofNat] using RankCert.power (R:=10021310617) (b:=1000)
    (by decide) RankCert.rightBounds x t hx

theorem mask_rank_left (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun u => ((1014/1000:ℝ)⁻¹)^(rank u)) ≤
      (9979043361/10000000000:ℝ)^t * (1109736750409/1099511627776) := by
  rw [inv_div]
  simpa only [Nat.cast_ofNat] using RankCert.power (R:=9979043361) (b:=1014)
    (by decide) RankCert.leftBounds x t hx

theorem mask_num (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun u => (num u : ℝ)/2^t) ≤ 820718058695/1099511627776 := by
  simpa only [Nat.cast_ofNat] using RankCert.shift RankCert.offsetBounds x t hx

theorem mask_num_cap (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (fun u => (num u : ℝ)/2^t) ≤ 3/4 :=
  (mask_num x t hx).trans (by norm_num)

#print axioms mask_rank_upper
#print axioms mask_rank_excess
#print axioms mask_rank_right
#print axioms mask_rank_left
#print axioms mask_num
#print axioms mask_num_cap
end CollatzLocal.TritCube.Path.Fan
end
end
