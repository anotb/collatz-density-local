module
public import FanTwinDefs
public import FanTideGroupRate
import all FanTideTruncate
import Mathlib.Tactic.Positivity

/-! Observe the exact accumulated rank and the available trits. Truncate on
the rank of the whole path before splitting it at the viewing date. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Twin
open Finset
set_option maxHeartbeats 1600000

theorem view_split (x J n : ℕ) (f : ℕ → ℕ → ℝ) :
    mean maskLaw x (J+n) (fun w => f (rank w) (walk x w)) =
    mean maskLaw x J (fun v => mean maskLaw (walk x v) n
      (fun w => f (rank v + rank w) (walk (walk x v) w))) := by
  induction J generalizing x f with
  | zero =>
    have h (g : List Bool → ℝ) : mean maskLaw x 0 g = g [] := by
      simp [mean,words,prob,mass]
    rw [h]
    simp only [rank,walk,Nat.zero_add]
  | succ J ih =>
    rw [Nat.succ_add,mean_step,mean_step]
    simp only [rank,walk]
    rw [ih (move x false) (fun k z => f (bit false+k) z),
        ih (move x true) (fun k z => f (bit true+k) z)]
    simp only [Nat.add_assoc]

def tritPart (d R n : ℕ) (f : ℕ → ℕ → ℝ) (k y : ℕ) : ℝ :=
  mean maskLaw y n (fun w =>
    if d+(k+rank w) ≤ R then f (k+rank w) (walk y w) else 0)

variable {d R J n : ℕ} {δ : ℝ} {f : ℕ → ℕ → ℝ}

theorem tritPart_mod (hd : 5 ≤ d)
    (hf : ∀ k x y : ℕ, x%3 ≠ 0 → y%3 ≠ 0 → x ≡ y [MOD 3^d] → f k x = f k y)
    (R n k y : ℕ) (hy : y%3 ≠ 0) :
    tritPart d R n f k (y%3^Gale.level R k) = tritPart d R n f k y := by
  have hlev : 5 ≤ Gale.level R k := le_max_left _ _
  have hz : y%3^Gale.level R k%3 ≠ 0 := by
    rwa [Nat.mod_mod_of_dvd y (dvd_pow_self _ (by omega))]
  unfold tritPart mean
  refine sum_congr rfl fun w _ => ?_
  by_cases h : d+(k+rank w) ≤ R
  · simp only [ite_eq_left h]
    exact trit_pull hd (hf _) w hz hy (Nat.mod_modEq _ _) (by unfold Gale.level; omega)
  · simp only [ite_eq_right h,mul_zero]

theorem tritPart_bound (hb : ∀ k y : ℕ, y%3 ≠ 0 → |f k y| ≤ δ)
    (d R n k y : ℕ) (hy : y%3 ≠ 0) :
    |tritPart d R n f k y| ≤ δ := by
  refine le_trans ?_ (expected_const maskFair y n δ).le
  unfold tritPart
  refine Tide.abs_mean_le fun w hw => ?_
  split
  · exact hb _ _ (walk_unit hy hw)
  · rw [abs_zero]
    exact (abs_nonneg _).trans (hb 0 y hy)

theorem truncate (hd : 5 ≤ d) (J n R : ℕ) (f : ℕ → ℕ → ℝ)
    (hb : ∀ k y : ℕ, y%3 ≠ 0 → |f k y| ≤ δ)
    (hf : ∀ k x y : ℕ, x%3 ≠ 0 → y%3 ≠ 0 → x ≡ y [MOD 3^d] → f k x = f k y) :
    ∃ M : Gale.View → ℝ, (∀ v, |M v| ≤ δ) ∧ ∀ x : ℕ, x%3 ≠ 0 →
      |mean maskLaw x (J+n) (fun w => f (rank w) (walk x w)) -
       mean maskLaw x J (fun w => M (Gale.view R (x,w)))| ≤
        δ * mean maskLaw x (J+n) (fun w => if R < d+rank w then 1 else 0) := by
  let M (v : Gale.View) :=
    if v.2%3 = 0 then 0 else tritPart d R n f v.1 v.2
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hb 0 1 (by decide))
  refine ⟨M,?_,?_⟩
  · intro v
    unfold M
    split
    · rwa [abs_zero]
    · exact tritPart_bound hb _ _ _ _ _ (by assumption)
  intro x hx
  let g (k y : ℕ) := if d+k ≤ R then f k y else 0
  have he : mean maskLaw x J (fun w => M (Gale.view R (x,w))) =
      mean maskLaw x (J+n) (fun w => g (rank w) (walk x w)) := by
    rw [view_split,mean,mean]
    refine sum_congr rfl fun v _ => ?_
    rcases (prob_nn maskFair x v).eq_or_lt with hz|hp
    · rw [← hz,zero_mul,zero_mul]
    have hy := walk_unit hx (prob_good maskFair _ _ hp)
    have hk : walk x v % 3^Gale.level R (rank v) % 3 ≠ 0 := by
      have hlev : 5 ≤ Gale.level R (rank v) := le_max_left _ _
      rwa [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
    simp only [M,Gale.view,ite_eq_right hk,tritPart_mod hd hf R n _ _ hy]
    rfl
  rw [he,← expected_mul]
  have sub (p q : List Bool → ℝ) : mean maskLaw x (J+n) p - mean maskLaw x (J+n) q =
      mean maskLaw x (J+n) (fun w => p w - q w) := by
    simp only [mean,mul_sub,sum_sub_distrib]
  rw [sub]
  refine Tide.abs_mean_le fun w hw => ?_
  by_cases h : d+rank w ≤ R
  · simp [g,h,not_lt.mpr h]
  · simpa [g,h,lt_of_not_ge h] using hb (rank w) _ (walk_unit hx hw)

#print axioms view_split
#print axioms tritPart_mod
#print axioms truncate
end CollatzLocal.TritCube.Path.Fan.Tide.Twin
end
end
