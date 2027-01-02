module
public import FanTideInfo
public import FanTideRankJoint
public import FanTideShift
public import FanTideRoot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Pointwise control for the two observations paid on the same path. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
theorem volume (l t : ℕ) (h : (2:ℕ)^5 * 3^(2*l) ≤ 3^2*2^(2*t)) :
    fixedFee l t ≤ -1.5 := by
  have hr : (2:ℝ)^5 * 3^(2*l) ≤ 3^2 * 2^(2*t) := by exact_mod_cast h
  have hu := Cash.lg_le (by positivity) hr
  rw [lg_mul (by positivity) (by positivity),lg_mul (by positivity) (by positivity)] at hu
  simp only [lg_pow,lg_two,Nat.cast_mul,Nat.cast_ofNat] at hu
  rw [fixedFee]
  linarith only [hu]

theorem lg_six : lg 6 ≤ 2.59 := by
  have hh : lg 6 = lg 2 + lg 3 := by rw [←lg_mul (by norm_num) (by norm_num)];norm_num
  linarith only [hh,lg_two,Cash.lg3_cost]


def topRank (t : ℕ) := (1009290063/1000000000:ℝ)^t * (1159748718/1000000000)

theorem mask146_unit {x : ℕ} (hr : x%243=146) : x%3 ≠ 0 := by omega

theorem bill_le {x t m l : ℕ} {P E : ℝ} {G : ℕ → ℝ}
    (hr : x%243=146) (hl : 2^t ≤ 2*3^l)
    (hv : fixedFee l t ≤ -1.5)
    (hp : mean maskLaw x t (fun w => -lg (G (rank w))) ≤ P)
    (he : topRank t ≤ E * (329/320:ℝ)^(l-m)) :
    mean maskLaw x t (fun w => bill l t m G Roll.turnPrior (x,w)) ≤ 5.369 + P + 24*E := by
  have hw : mean maskLaw x t (fun w => lg (maskW (walk x w)/maskW x)) ≤ 0.673 := by
    simpa only [expected_const maskFair] using expected_mono (x:=x) (t:=t) maskFair
      (f:=fun w => lg (maskW (walk x w)/maskW x)) (g:=fun _ => 0.673)
      (fun w _ _ => mask_weight146 _ _ hr)
  have hd := Roll.mean_turns_le maskFair x t l hl 1.803 (mask_shift146 x t hr)
  have hrank := (mask_rank_exact x t (mask146_unit hr)).trans he
  have hu : mean maskLaw x t (fun w => extra m l (rank w)) ≤ 24*E := by
    have hb : ∀ k, extra m l k = (24/(329/320:ℝ)^(l-m))*(329/320:ℝ)^k := by
      intro k
      unfold extra
      ring
    simp only [hb,expected_mul]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
    exact mul_le_mul_of_nonneg_left hrank (by norm_num)
  simp only [bill,expected_add,expected_const maskFair]
  linarith only [hv,hw,hp,hd,hu,lg_six]

theorem loss_le {x t m k F : ℕ} {B : Finset ℕ} (hx : x%3 ≠ 0)
    (hf : 59*t+540*140 ≤ 540*F)
    (hk : topRank t ≤ (5/10000:ℝ)*(329/320:ℝ)^(k+1))
    (hg : gain x t m k B ≤ 1/2^F) :
    mean maskLaw x t (fun w => miss m B (x,w)) ≤ 0.00173 := by
  have hb := likelihood_price (C:=1024) (b:=12) hx
    (by norm_num : (1:ℝ) ≤ 329/320) (by decide) (by decide +kernel) hf (mask_rank_exact x t hx) hg
  have ha := (div_le_iff₀ (by positivity : (0:ℝ)<(329/320:ℝ)^(k+1))).mpr hk
  unfold topRank at ha
  linarith only [hb,ha]

end Tide
#print axioms Tide.bill_le
#print axioms Tide.loss_le
end CollatzLocal.TritCube.Path.Fan
end
end
