module

public import Level.Descent.Crossings.Boundary

/-! Moving the strip through a first-visit test costs a boundary term only at the bottom scale. -/

@[expose] public section
namespace CollatzLocal.Line
open CollatzLocal.Descent hiding weight
open Finset CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime

variable {a n Y x P k : ℕ} {E : Finset ℕ}

def charge (a Y : ℕ) (E : Finset ℕ) := if Y ≤ 3 * a then ∅ else boundary Y E

theorem strip_nn (a x : ℕ) : 0 ≤ strip a x := by
  unfold strip Power.step
  split <;> split <;> first | norm_num1; done | omega

theorem mask_move (a Y : ℕ) (E : Finset ℕ) (x : ℕ) :
    mask Y E (strip a ∘ tmap) x ≤ (mask Y E (strip a) ∘ tmap) x +
      if x ∈ charge a Y E then 1 else 0 := by
  have h0 : (0 : ℝ) ≤ if x ∈ charge a Y E then 1 else 0 := by split <;> norm_num
  rw [Function.comp_apply, mask, mask, Function.comp_apply]
  by_cases hm : Miss Y E x
  · rw [ite_eq_left hm]
    by_cases ht : Y ≤ tmap x
    · rw [ite_eq_left ((miss_shift hm.1 ht).mp hm)]
      exact le_add_of_nonneg_right h0
    rw [ite_eq_right (show ¬ Miss Y E (tmap x) from fun hh => ht hh.1), zero_add]
    by_cases he : Y ≤ 3 * a
    · have hz : strip a (tmap x) = 0 := by
        rw [strip, Power.step, Power.step, ite_eq_right (by omega), ite_eq_right (by omega),
          sub_self]
      exact hz.le.trans h0
    have hc : x ∈ charge a Y E := by
      rw [charge, ite_eq_right he]
      exact hm.exit (lt_of_not_ge ht)
    rw [ite_eq_left hc]
    exact (le_abs_self _).trans ((test_strip a).1 _)
  rw [ite_eq_right hm]
  refine add_nonneg ?_ h0
  split
  · exact strip_nn _ _
  · exact le_rfl

theorem mask_shift (a Y : ℕ) (E : Finset ℕ) (k n P : ℕ) :
    observe 1 k n P (mask Y E (cross (3 * a))) - observe 1 k n P (mask Y E (cross a)) ≤
      (observe 1 k n P (mask Y E (strip a) ∘ tmap) - observe 1 k n P (mask Y E (strip a))) +
        ∑ x ∈ charge a Y E, weight 1 k n x := by
  classical
  have hc : (∑ x ∈ range P, (if x ∈ charge a Y E then weight 1 k n x else 0)) ≤
      ∑ x ∈ charge a Y E, weight 1 k n x := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2) fun _ _ _ =>
      weight_nn ..
  refine le_trans ?_ (add_le_add_right hc _)
  unfold observe
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have he : mask Y E (cross (3 * a)) x - mask Y E (cross a) x =
      mask Y E (strip a ∘ tmap) x - mask Y E (strip a) x := by
    simp only [mask, cross, strip, Function.comp_apply]
    split <;> ring
  rw [← mul_sub, he, ← mul_sub]
  have hh := mul_le_mul_of_nonneg_left (mask_move a Y E x) (weight_nn 1 k n x)
  rw [mul_add, mul_ite, mul_one, mul_zero] at hh
  linarith only [hh]

theorem flux_step (ha : 0 < a) (hp : 3 * a ≤ P) (hn : 92000 ≤ n)
    (hd : 3 ^ n ∣ a) (hk : 2 ^ 40 ≤ k) (hm : k ^ 2 ≤ n)
    (hy : Y ≤ 3 * a ∨ Y ≤ 9 * a ∧ E.card * n ^ 8 ≤ Y) :
    observe 1 k (n + 1) (6 * P) (mask Y E (cross (3 * a))) ≤
      observe 1 k n (6 * P) (mask Y E (cross a)) + 2500000 / (n : ℝ) ^ 2 := by
  have hc : ∑ x ∈ charge a Y E, weight 1 k n x ≤ 2000 / (n : ℝ) ^ 2 := by
    rw [charge]
    split
    · rw [sum_empty]
      positivity
    · next h =>
        have he := hy.resolve_left h
        exact boundary_bound ha (le_of_not_ge h) he.1 (by omega) hd he.2 k
  have hu := (le_abs_self _).trans (shift_bound ha (B := 1) ha hp hn hd
    (mask_test Y E (test_strip a)) hk hm)
  have hs := (mask_shift a Y E k n (6 * P)).trans (add_le_add hu hc)
  have hd' : 3 ^ (n + 1) ∣ 3 * a := by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ hd
  have hv := (le_abs_self _).trans (observe_prec (by omega : 0 < 3 * a) hd' (Nat.le_succ n)
    (mask_test Y E (test_cross (3 * a))) 1 k (6 * P))
  have h1 := distance_bound (hn.trans (Nat.le_succ n)) (Nat.le_succ n) (by omega)
  have h2 : 94000 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 94000 / (n : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_succ n) _)
  have h3 := h1.trans h2
  simp only [div_eq_mul_inv] at hs h3 ⊢
  linarith only [hs, hv, h3, show 0 ≤ ((n : ℝ) ^ 2)⁻¹ by positivity]

end CollatzLocal.Line
end
