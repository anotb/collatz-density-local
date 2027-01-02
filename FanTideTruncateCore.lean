module
public import FanTideDefs
public import FanSoloRatesWord
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity

/-! A path of rank r reads r input trits in addition to the precision needed
at the destination. Every unmarked step preserves all remaining trits. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset

set_option maxHeartbeats 1450000

private theorem move_affine {x : ℕ} {e : Bool} (h : legal x e) :
    3^(bit e) * move x e + bit e = 2*x := by
  cases e <;> simp [legal,bit,move] at *
  omega

private theorem move_drop {x y r : ℕ} {e : Bool}
    (hx : legal x e) (hy : legal y e) (h : x ≡ y [MOD 3^(bit e + r)]) :
    move x e ≡ move y e [MOD 3^r] := by
  apply Nat.ModEq.mul_left_cancel' (show (3:ℕ)^(bit e) ≠ 0 by positivity)
  apply Nat.ModEq.add_right_cancel' (bit e)
  rw [move_affine hx,move_affine hy,← pow_add]
  exact h.mul_left 2

private theorem same_law {x y r : ℕ} (hr : 5 ≤ r) (h : x ≡ y [MOD 3^r])
    (e : Bool) : maskLaw x e = maskLaw y e := by
  have hm : x%243 = y%243 := h.of_dvd (Nat.pow_dvd_pow 3 hr)
  rw [← maskLaw_mod x e, ← maskLaw_mod y e, hm]

/-- The weighted observable has fixed trit precision even for infeasible words,
because their first forbidden letter has zero weight. -/
theorem trit_pull {d : ℕ} {f : ℕ → ℝ}
    (hd : 5 ≤ d)
    (hf : ∀ x y : ℕ, x%3 ≠ 0 → y%3 ≠ 0 → x ≡ y [MOD 3^d] → f x = f y)
    (w : List Bool) {x y R : ℕ} (hx : x%3 ≠ 0) (hy : y%3 ≠ 0)
    (h : x ≡ y [MOD 3^R]) (hr : d + rank w ≤ R) :
    prob maskLaw x w * f (walk x w) = prob maskLaw y w * f (walk y w) := by
  induction w generalizing x y R with
  | nil =>
    simp only [prob,mass,walk,one_mul]
    exact hf x y hx hy (h.of_dvd (Nat.pow_dvd_pow 3 (by omega)))
  | cons e w ih =>
    rw [rank] at hr
    have he := same_law (by omega : 5 ≤ R) h e
    change maskLaw x e * prob maskLaw (move x e) w * f (walk (move x e) w) =
      maskLaw y e * prob maskLaw (move y e) w * f (walk (move y e) w)
    rw [← he,mul_assoc,mul_assoc]
    rcases (maskFair.nn x e).eq_or_lt with hz|hp
    · rw [← hz,zero_mul,zero_mul]
    have hx' := maskFair.action _ _ hp
    have hy' := maskFair.action y e (he ▸ hp)
    have hm : move x e ≡ move y e [MOD 3^(d + rank w)] :=
      move_drop hx' hy' (h.of_dvd (Nat.pow_dvd_pow 3 (by omega)))
    exact congrArg (maskLaw x e * ·)
      (ih (next_unit hx hx') (next_unit hy hy') hm le_rfl)

private theorem reward_low (k x y : ℕ) (hx : x%3 ≠ 0) (hy : y%3 ≠ 0)
    (h : x ≡ y [MOD 3^6]) : reward k x = reward k y := by
  have he (e : Bool) : edgeB x e = edgeB y e := by
    have hm : x%729 = y%729 := h
    have hn : move x e % 243 = move y e % 243 := by
      rw [← mask_move_mod729 x e hx, ← mask_move_mod729 y e hy, hm]
    unfold edgeB Read.B Read.chi
    rw [← maskW_mod (move x e), ← maskW_mod (move y e),
        ← maskH_mod243 (move x e), ← maskH_mod243 (move y e), hn]
  rw [reward,reward,he false,he true,same_law (by decide) h false,
    same_law (by decide) h true]

private theorem rank_bound (w : List Bool) : rank w ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons e w ih =>
    have : bit e ≤ 1 := by cases e <;> decide
    rw [rank,List.length_cons]
    omega

theorem moment_low (k n x y : ℕ) (hx : x%3 ≠ 0) (hy : y%3 ≠ 0)
    (h : x ≡ y [MOD 3^(6+n)]) : moment k n x = moment k n y := by
  unfold moment
  rw [← Solo.walk_step,← Solo.walk_step,mean,mean]
  refine sum_congr rfl fun w hw => ?_
  have hr := (rank_bound w).trans_eq ((mem_words n w).mp hw)
  exact trit_pull (by decide) (reward_low k) w hx hy h (by omega)

#print axioms trit_pull
#print axioms moment_low
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
