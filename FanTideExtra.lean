module
public import FanTideRead
public import FanFigure
public import FanRoll
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A common price for unrecovered trits and the low-precision decoder. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide

set_option maxRecDepth 18000
set_option exponentiation.threshold 200000
def extra (m l k : ℕ) : ℝ :=
  24 * (329/320:ℝ)^k / (329/320:ℝ)^(l-m)

private theorem ramp (n : ℕ) : (n : ℝ) ≤ 14 * (329/320:ℝ)^n := by
  have small (k : ℕ) (hk : k ≤ 36) : (k : ℝ) ≤ 14 * (329/320:ℝ)^k := by
    have test : ∀ j : Fin 37, j.val * 320^j.val ≤ 14 * 329^j.val := by decide +kernel
    rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact_mod_cast test ⟨k, Nat.lt_succ_of_le hk⟩
  rcases le_total n 36 with hn|hn
  · exact small n hn
  induction n, hn using Nat.le_induction with
  | base => exact small 36 le_rfl
  | succ n hn ih =>
    have he : (36 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,he]

theorem extra_le {m l k t : ℕ} (hm : 600 ≤ m) (hl : m ≤ l) (ht : t ≤ 31000) :
    ((k+m-l:ℕ):ℝ)*lg 3 + (if k+5 ≤ l then 0 else (3:ℝ)*t) ≤ extra m l k := by
  by_cases hs : k + m ≤ l
  · rw [Nat.sub_eq_zero_of_le hs,ite_eq_left (by omega)]
    simp only [Nat.cast_zero,zero_mul,add_zero]
    unfold extra
    positivity
  rw [show extra m l k = 24*(329/320:ℝ)^(k+m-l) by
        rw [extra,div_eq_iff (by positivity),mul_assoc,←pow_add,show k+m-l+(l-m)=k by omega]]
  have hp := mul_le_mul_of_nonneg_left Cash.lg3_cost (Nat.cast_nonneg (α:=ℝ) (k+m-l))
  have hr := ramp (k+m-l)
  split
  · linarith only [hp,hr,Nat.cast_nonneg (α:=ℝ) (k+m-l)]
  · have ht' : (t:ℝ) ≤ 31000 := by exact_mod_cast ht
    have high : (93000:ℝ) ≤ (329/320:ℝ)^(k+m-l) := by
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 329/320) (by omega : 500 ≤ k+m-l))
      rw [div_pow,le_div_iff₀ (by positivity)]
      exact_mod_cast (by decide +kernel : (93000:ℕ)*320^500 ≤ 329^500)
    linarith only [hp,hr,ht',high]

end Tide
#print axioms Tide.extra_le
end CollatzLocal.TritCube.Path.Fan
end
end
