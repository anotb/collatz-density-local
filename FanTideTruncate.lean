module
public import FanTideTruncateCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Separate the contribution determined by a fixed number of trits from
the error due to paths whose rank exceeds the available precision. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset

set_option maxHeartbeats 1450000

private theorem abs_mean_le {x t : ℕ} {f g : List Bool → ℝ}
    (h : ∀ w, good x w → |f w| ≤ g w) :
    |mean maskLaw x t f| ≤ mean maskLaw x t g := by
  rw [mean,mean]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rcases (prob_nn maskFair x w).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul,abs_zero]
  rw [abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (h w (prob_good maskFair x w hp)) hp.le

private theorem residual_bound {x t u : ℕ} {f : List Bool → ℝ} {β δ P : ℝ}
    (hβ : 1 ≤ β) (hd : 0 ≤ δ)
    (hf : ∀ w, good x w → |f w| ≤ δ)
    (hp : mean maskLaw x t (fun w => β^rank w) ≤ P*β^u) :
    |mean maskLaw x t f -
      mean maskLaw x t (fun w => if rank w ≤ u then f w else 0)| ≤ δ*P := by
  have hpos : 0 < β := zero_lt_one.trans_le hβ
  have hs : 0 ≤ δ / β^u := by positivity
  have eq : mean maskLaw x t f -
      mean maskLaw x t (fun w => if rank w ≤ u then f w else 0) =
      mean maskLaw x t (fun w => f w - if rank w ≤ u then f w else 0) := by
    simp only [mean,mul_sub,sum_sub_distrib]
  rw [eq]
  calc
    _ ≤ mean maskLaw x t (fun w => δ / β^u * β^rank w) := by
      refine abs_mean_le fun w hw => ?_
      split
      · rw [sub_self,abs_zero]; exact mul_nonneg hs (pow_nonneg hpos.le _)
      · rename_i hu
        rw [sub_zero]
        refine (hf w hw).trans ?_
        calc
          δ = δ / β^u * β^u := (div_mul_cancel₀ δ (pow_pos hpos u).ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ (by omega)) hs
    _ = δ / β^u * mean maskLaw x t (fun w => β^rank w) := expected_mul _ _ _ _ _
    _ ≤ δ / β^u * (P*β^u) := mul_le_mul_of_nonneg_left hp hs
    _ = δ * P := by field_simp

/-- The first t steps are retained only on paths of rank at most u. -/
def tritPart (k n t u : ℕ) (b : ℝ) (x : ℕ) : ℝ :=
  mean maskLaw x t (fun w => if rank w ≤ u then moment k n (walk x w) - b else 0)

theorem tritPart_mod {k n t u R : ℕ} {b : ℝ} (hR : 6+n+u ≤ R)
    (x : ℕ) (hx : x%3 ≠ 0) :
    tritPart k n t u b (x%3^R) = tritPart k n t u b x := by
  have hd : 3 ∣ 3^R := dvd_pow_self _ (by omega)
  have hy : x%3^R%3 ≠ 0 := by rwa [Nat.mod_mod_of_dvd x hd]
  have hf : ∀ x y : ℕ, x%3 ≠ 0 → y%3 ≠ 0 → x ≡ y [MOD 3^(6+n)] →
      moment k n x - b = moment k n y - b := by
    intro a c ha hc he
    rw [moment_low k n a c ha hc he]
  unfold tritPart mean
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : rank w ≤ u
  · simp only [ite_eq_left hw]
    exact trit_pull (f := fun y => moment k n y - b) (by omega : 5 ≤ 6+n) hf w hy hx
      (Nat.mod_modEq x (3^R)) (by omega)
  · simp only [ite_eq_right hw,mul_zero]

theorem truncate_general {k n j u R : ℕ} {b δ P β : ℝ}
    (hj : n ≤ j) (hR : 6+n+u ≤ R) (hβ : 1 ≤ β)
    (hb : ∀ y : ℕ, y%3 ≠ 0 → |moment k n y-b| ≤ δ)
    (hp : ∀ x : ℕ, x%3 ≠ 0 →
      mean maskLaw x (j-n) (fun w => β^rank w) ≤ P*β^u) :
    ∃ M : ℕ → ℝ, ∀ x : ℕ, x%3 ≠ 0 →
      |M (x%3^R)| ≤ δ ∧ |moment k j x - b - M (x%3^R)| ≤ δ*P := by
  refine ⟨tritPart k n (j-n) u b, ?_⟩
  intro x hx
  rw [tritPart_mod hR x hx]
  have hd : 0 ≤ δ := (abs_nonneg _).trans (hb x hx)
  have hf : ∀ w, good x w → |moment k n (walk x w) - b| ≤ δ :=
    fun _ hw => hb _ (walk_unit hx hw)
  constructor
  · refine le_trans ?_ (expected_const maskFair x (j-n) δ).le
    unfold tritPart
    refine abs_mean_le fun w hw => ?_
    split
    · exact hf w hw
    · rw [abs_zero]; exact hd
  · have hs : mean maskLaw x (j-n) (fun w => moment k n (walk x w)) = moment k j x := by
      rw [Solo.walk_step maskLaw (moment k n)]
      unfold moment
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]
    have eq : mean maskLaw x (j-n) (fun w => moment k n (walk x w)-b) =
        moment k j x - b := by
      rw [← hs]
      conv => rhs; rhs; rw [← expected_const maskFair x (j-n) b]
      simp only [mean,mul_sub,sum_sub_distrib]
    rw [← eq]
    exact residual_bound (f := fun w => moment k n (walk x w)-b) hβ hd hf (hp x hx)

theorem truncate {j u R : ℕ} {b δ P : ℝ}
    (hj : 71 ≤ j) (hR : 77+u ≤ R)
    (hb : ∀ y : ℕ, y%3 ≠ 0 → |moment 1 71 y-b| ≤ δ)
    (hp : ∀ x : ℕ, x%3 ≠ 0 →
      mean maskLaw x (j-71) (fun w => (329/320:ℝ)^rank w) ≤ P*(329/320:ℝ)^u) :
    ∃ M : ℕ → ℝ, ∀ x : ℕ, x%3 ≠ 0 →
      |M (x%3^R)| ≤ δ ∧ |moment 1 j x - b - M (x%3^R)| ≤ δ*P :=
  truncate_general hj hR (by norm_num : (1:ℝ) ≤ 329/320) hb hp

#print axioms tritPart_mod
#print axioms truncate_general
#print axioms truncate
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
