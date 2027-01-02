module
public import FanInitialLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Early single-letter marginals of the stationary mask. The envelope
is uniform over all natural lifts and stays constant from date 40 on. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan

open Finset
set_option maxHeartbeats 1400000

def initialDelta (i : ℕ) : ℝ := (Initial.priceN i : ℝ) / 1000000

theorem initialDelta_nonneg (i : ℕ) : 0 ≤ initialDelta i := by
  unfold initialDelta
  positivity

theorem initialDelta_exact : ∑ i ∈ range 92, initialDelta i = 4837424 / 1000000 := by
  have ht (n : ℕ) : ∑ i ∈ range n, Initial.priceN i = Initial.priceTotal n := by
    induction n with
    | zero => simp [Initial.priceTotal]
    | succ n ih => rw [sum_range_succ,ih,Initial.priceTotal]
  simp only [initialDelta,div_eq_mul_inv,← sum_mul,← Nat.cast_sum,ht,Initial.total,Nat.cast_ofNat]

theorem initialDelta_sum : ∑ i ∈ range 92, initialDelta i ≤ 485 / 100 := by
  rw [initialDelta_exact]
  norm_num

namespace Initial

private theorem base (x : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    maskLaw x e ≤ (upper x 0 e : ℝ)/1000000 := by
  rw [maskLaw_eq x e hx, div_le_div_iff₀ (maskW_pos x hx) (by norm_num)]
  have h : (1000000:ℝ)*maskWeight x e ≤ (maskWN x : ℝ)*entry x 0 e := by
    exact_mod_cast entry_zero x e hx
  rw [upper,ite_eq_left (by decide : 0<40),maskW,mul_comm,mul_comm (entry x 0 e : ℝ)]
  exact h

private theorem row (x i : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    maskLaw x false * ((upper (move x false) i e : ℝ)/1000000) +
    maskLaw x true * ((upper (move x true) i e : ℝ)/1000000) ≤
        (upper x (i+1) e : ℝ)/1000000 := by
  rw [maskLaw_expect_le x hx,maskA_mod,maskB_mod,maskW]
  have h : (maskA x:ℝ) * upper (move x false) i e +
      (maskB x:ℝ) * upper (move x true) i e ≤ (maskWN x:ℝ) * upper x (i+1) e := by
    exact_mod_cast upper_step x i e hx
  linarith only [h]

theorem upper_mean (x i : ℕ) (e : Bool) (hx : x%3 ≠ 0) :
    mean maskLaw x i (fun w => maskLaw (walk x w) e) ≤
      (nominal e : ℝ)/1000000 + initialDelta i := by
  have h := mean_affine_le maskFair
    (fun y _ w => maskLaw (walk y w) e) (fun y j => (upper y j e : ℝ)/1000000)
    (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ _ _ => zero_le_one) (fun y hy => base y e hy)
    (by intro y j a _ _ w _ _; simp [walk])
    (by intro y j hy; simpa only [zero_add,one_mul] using row y j e hy) x i hx
  apply h.trans
  rw [initialDelta,← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (upper_le x i e)) (by norm_num)

end Initial

theorem maskInitial (x i : ℕ) (hx : x%3 ≠ 0) :
    |mean maskLaw x i (fun w => maskLaw (walk x w) true) - 152/1000| ≤ initialDelta i := by
  have h := Initial.upper_mean x i false hx
  have g := Initial.upper_mean x i true hx
  have ht : mean maskLaw x i (fun w => maskLaw (walk x w) false) +
      mean maskLaw x i (fun w => maskLaw (walk x w) true) = 1 := by
    rw [← expected_add]
    simp only [maskFair.total,expected_const maskFair]
  norm_num [Initial.nominal] at h g
  rw [abs_le]
  constructor <;> linarith only [h,g,ht]

#print axioms maskInitial
#print axioms initialDelta_sum
#print axioms initialDelta_exact

end CollatzLocal.TritCube.Path.Fan
end
end
