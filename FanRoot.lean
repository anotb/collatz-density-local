module
public import FanRootData
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single 22nd-root factor and potential control every length of the
reverse process, for every natural unit and every choice of its high trits. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan

set_option maxHeartbeats 1500000

theorem rootVN_mod (x : ℕ) : rootVN (x%6561) = rootVN x := by
  rw [rootVN,rootVN,Nat.mod_mod,Nat.mod_mod_of_dvd x (by decide : 729 ∣ 6561)]

theorem rootVN_le_top (x : ℕ) : rootVN x ≤ rootTop x := by
  have h : x%6561 = x%2187 ∨ x%6561 = x%2187+2187 ∨ x%6561 = x%2187+4374 := by
    have a := Nat.div_add_mod (x%6561) 2187
    rw [Nat.mod_mod_of_dvd x (by decide : 2187 ∣ 6561)] at a
    have b : x%6561 / 2187 < 3 := by omega
    omega
  rw [← rootVN_mod x, rootTop]
  rcases h with h|h|h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact (le_max_left _ _).trans (le_max_right _ _)
  · rw [h]; exact (le_max_right _ _).trans (le_max_right _ _)

private theorem root_all (x : ℕ) (hx : x%3 ≠ 0) : rootRow x := by
  have h := root_row_fin (x%6561) (Nat.mod_lt _ (by decide))
  have h3 : (x%6561)%243 = x%243 := Nat.mod_mod_of_dvd x (by decide)
  have hA : maskA (x%6561) = maskA x := by
    rw [← maskA_mod (x%6561),h3,maskA_mod]
  have hB : maskB (x%6561) = maskB x := by
    rw [← maskB_mod (x%6561),h3,maskB_mod]
  have hW : maskWN (x%6561) = maskWN x := by
    rw [← maskWN_mod (x%6561),h3,maskWN_mod]
  have h0 : (2*(x%6561))%6561 = (2*x)%6561 := by omega
  have h1 : ((2*(x%6561)-1)/3)%2187 = ((2*x-1)/3)%2187 := by
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (2*x-1)]
    have a : (2*(x%6561)-1)%6561 = (2*x-1)%6561 := by omega
    exact congrArg (· / 3) a
  have hV : rootVN (2*(x%6561)) = rootVN (2*x) := by
    rw [← rootVN_mod (2*(x%6561)),h0,rootVN_mod]
  have hS : rootEntry (2*(x%6561)) false = rootEntry (2*x) false := by
    have a := congrArg (· % 243) h0
    simp only [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 6561)] at a
    rw [rootEntry,rootEntry,a]
  have hM : rootEntry ((2*(x%6561)-1)/3) true = rootEntry ((2*x-1)/3) true := by
    have a := congrArg (· % 243) h1
    simp only [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 2187)] at a
    rw [rootEntry,rootEntry,a]
  have hT : rootTop ((2*(x%6561)-1)/3) = rootTop ((2*x-1)/3) := by
    rw [rootTop,rootTop,h1]
  unfold rootRow at h
  rw [rootVN_mod,hA,hB,hW,hV,hS,hM,hT] at h
  exact h

theorem rootVN_lower (x : ℕ) : 1099511627776 ≤ rootVN x := Nat.le_add_right _ _

theorem rootVN_upper (x : ℕ) (hx : x%3 ≠ 0) : rootVN x ≤ 1155735295363 :=
  (root_all x hx).1.trans_eq rootHigh_eq

theorem root_row_nat (x : ℕ) (hx : x%3 ≠ 0) :
    maskA x * (rootEntry (move x false) false * rootVN (move x false)) +
    maskB x * (rootEntry (move x true) true * rootVN (move x true)) ≤
    981209671262 * rootVN x * maskWN x := by
  apply le_trans _ (root_all x hx).2
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (rootVN_le_top ((2*x-1)/3))))

def maskRoot : Kernel := fun x e => (rootEntry (move x e) e : ℝ) / 1000000000000

def maskRootV (x : ℕ) : ℝ := rootVN x

theorem maskRoot_nn (x : ℕ) (e : Bool) : 0 ≤ maskRoot x e := by
  unfold maskRoot
  positivity

theorem maskRootBound : RootBound maskP maskRoot 22 where
  nn x e _ _ := maskRoot_nn x e
  cover x e hx he := by
    let y := move x e
    have hw : 0 < maskW y := maskW_pos _ (next_unit hx he)
    have hcast : (if e then maskH y else maskW y - maskH y) =
        ((if e then maskHN y else maskWN y - maskHN y : ℕ) : ℝ) := by
      cases e <;> simp only [maskH,maskW,Bool.false_eq_true,↓reduceIte,
        Nat.cast_sub (maskHN_le y)]
    change (if e then maskH y else maskW y - maskH y) / maskW y ≤
      ((rootEntry y e : ℝ) / 1000000000000)^22
    rw [hcast, div_pow, div_le_div_iff₀ hw (by positivity)]
    unfold maskW
    exact_mod_cast root_power y e

private theorem clear_row {x a b c v w s m : ℕ}
    (h : a*(s*v)+b*(m*w) ≤ 981209671262*c*maskWN x) :
    a*((s:ℝ)/1000000000000 * v)+b*((m:ℝ)/1000000000000 * w) ≤
      981209671262/1000000000000*c*maskW x := by
  have h' : (a:ℝ)*(s*v)+(b:ℝ)*(m*w) ≤ 981209671262*c*maskW x := by
    unfold maskW
    exact_mod_cast h
  linarith only [h']

theorem maskRoot_row (x : ℕ) (hx : x%3 ≠ 0) :
    maskLaw x false * (maskRoot x false * maskRootV (move x false)) +
    maskLaw x true * (maskRoot x true * maskRootV (move x true)) ≤
      981209671262/1000000000000 * maskRootV x := by
  rw [maskLaw_expect_le x hx,maskA_mod,maskB_mod]
  exact clear_row (x := x) (root_row_nat x hx)

theorem maskRoot_mean (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (edgeProduct maskRoot x) ≤
      (981209671262/1000000000000)^t * maskRootV x / 1099511627776 := by
  refine mean_product_le maskFair maskRoot maskRootV _ _ (by norm_num) (by norm_num)
    ?_ (fun y e _ _ => maskRoot_nn y e) maskRoot_row x t hx
  intro y _
  unfold maskRootV
  exact_mod_cast rootVN_lower y

theorem maskRoot_mean_le (x t : ℕ) (hx : x%3 ≠ 0) :
    mean maskLaw x t (edgeProduct maskRoot x) ≤
      (981209671262/1000000000000)^t * (1155735295363/1099511627776) := by
  have h : maskRootV x ≤ 1155735295363 := by
    unfold maskRootV
    exact_mod_cast rootVN_upper x hx
  apply (maskRoot_mean x t hx).trans
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)

#print axioms maskRootBound
#print axioms maskRoot_row
#print axioms maskRoot_mean_le

end CollatzLocal.TritCube.Path.Fan
end
end
