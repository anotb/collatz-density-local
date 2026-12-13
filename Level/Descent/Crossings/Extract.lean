module

public import Level.Descent.Crossings.Stack

/-! Recovering the unsigned weight restricted to trajectories that fail the landing test. -/

@[expose] public section
namespace CollatzLocal.Line
open CollatzLocal.Descent hiding weight span
open Finset CollatzLocal.Power CollatzLocal.Rival CollatzLocal.Slide

variable {k a x : ℕ}

private theorem endpoint_small (hb : 0 < a) (big : 2 ^ 40 ≤ k)
    (hx : x < 2 ^ (span k) * (3 * (2 ^ (128 * k) * a))) (h : ¬largeCount k x) :
    advance x (128 * k) < 3 * (2 ^ (128 * k) * a) := by
  let Y := 3 * (2 ^ (128 * k) * a)
  have h1 : 2 ^ (128 * k) ≤ Y := by
    have := Nat.le_mul_of_pos_right (2 ^ (128 * k)) hb
    unfold Y
    omega
  have h2 : 2 ^ (128 * k) ≤ 2 ^ (span k) * Y :=
    h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hu : x + 2 ^ (128 * k) < 2 ^ (9 * k) * Y := by
    have he : span k + 1 ≤ 9 * k := by unfold span; omega
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right Y (Nat.pow_le_pow_right (by decide) he))
    rw [pow_succ', mul_assoc]
    exact lt_of_lt_of_eq ((add_lt_add_of_lt_of_le hx h2)) (two_mul _).symm
  have he : 3 ^ (72 * k) * 2 ^ (9 * k) ≤ 2 ^ (128 * k) := by
    rw [pow_mul, pow_mul 2 9, pow_mul 2 128, ←mul_pow]
    exact Nat.pow_le_pow_left (by decide +kernel) k
  have ho : oddCount x (128 * k) ≤ 72 * k := le_of_not_gt h
  have hh : 2 ^ (128 * k) * (advance x (128 * k) + 1) ≤ 2 ^ (128 * k) * Y :=
    calc
      _ ≤ 3 ^ (72 * k) * (2 ^ (9 * k) * Y) := (advance_upper x (128 * k)).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ho) hu.le)
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ he
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

open Classical in
theorem masked_mass (ha : 0 < a) (big : 2 ^ 40 ≤ k) (hd : 3 ^ (k ^ 2) ∣ a) (Y : ℕ) (E : Finset ℕ) :
    ∑ x ∈ Ico (3 * (2 ^ (128 * k) * a)) (2 ^ (span k) * (3 * (2 ^ (128 * k) * a))),
        (if Miss Y E x then weight 1 k (k ^ 2) x else 0) ≤
    observe 1 k (k ^ 2) (6 * cover a (128 * k)) (mask Y E (crossed (2 ^ (128 * k) * a) (128 * k))) +
      ((2 * (128 * k) : ℕ) : ℝ) * (2000 / ((k ^ 2 : ℕ) : ℝ) ^ 2) := by
  let h := 128 * k
  let A := 3 * (2 ^ h * a)
  let P := cover a h
  let I := Ico A (2 ^ (span k) * A)
  let U := Ico (3 * a) P
  let g := crossed (2 ^ h * a) h
  let w := fun x => if Miss Y E x then weight 1 k (k ^ 2) x else 0
  let f := fun x => if largeCount k x then rho (k ^ 2) x / (x : ℝ) else 0
  have h1 : I ⊆ U := by
    intro x hx
    obtain ⟨l, u⟩ := mem_Ico.mp hx
    have ha' : 3 * a ≤ A := by
      unfold A
      rw [Nat.mul_left_comm]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    refine mem_Ico.mpr ⟨ha'.trans l, u.trans_le ?_⟩
    unfold A P cover
    rw [Nat.mul_left_comm 3 (2 ^ h), two_mul, pow_add, mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (short_span big))
  have eq : observe 1 k (k ^ 2) (6 * P) (mask Y E g) = ∑ x ∈ U, w x * g x := by
    have ew (x : ℕ) : weight 1 k (k ^ 2) x * mask Y E g x = w x * g x := by
      unfold mask w
      split <;> simp
    rw [observe]
    simp_rw [ew]
    symm
    refine sum_subset (fun x hx => mem_range.mpr (by have := (mem_Ico.mp hx).2; omega)) ?_
    intro x _ hx
    have he : g x = 0 := by
      by_contra hg
      exact hx (mem_Ico.mpr (crossed_span le_rfl x hg))
    rw [he, mul_zero]
  have hi : ∑ x ∈ U, f x ≤ (↑(2 * h : ℕ) : ℝ) * (2000 / ((k ^ 2 : ℕ) : ℝ) ^ 2) := by
    exact octave_sum (dvd_mul_of_dvd_right hd 3) (f := f)
      (fun b hb hd' => rare_octave big (by omega) hd') (2 * h)
  have he (x : ℕ) : w x * g x + f x ≥ (if x ∈ I then w x else 0) := by
    have wn : 0 ≤ w x := by
      unfold w
      split
      · exact weight_nn ..
      · exact le_rfl
    have wu : w x ≤ rho (k ^ 2) x / x := by
      unfold w
      split
      · exact weight_bound ..
      · exact div_nonneg (rho_nn ..) (by positivity)
    have hr : 0 ≤ rho (k ^ 2) x / x := wn.trans wu
    by_cases hx : x ∈ I
    · obtain ⟨l, u⟩ := mem_Ico.mp hx
      have hs : Power.step (2 ^ h * a) x = 1 := ite_eq_left l
      rw [ite_eq_left hx]
      unfold f g crossed
      rw [hs]
      by_cases hc : largeCount k x
      · rw [ite_eq_left hc]
        unfold Power.step
        split <;> linarith
      · have hv : Power.step (2 ^ h * a) (advance x h) = 0 := ite_eq_right
          (not_le_of_gt (endpoint_small ha big u hc))
        rw [ite_eq_right hc, hv]
        linarith
    · rw [ite_eq_right hx]
      by_cases hc : largeCount k x
      · unfold f g crossed
        rw [ite_eq_left hc]
        unfold Power.step
        split <;> split <;> linarith
      · unfold f g crossed
        rw [ite_eq_right hc, add_zero]
        refine mul_nonneg wn (sub_nonneg.mpr ?_)
        unfold Power.step
        split
        · next hstep =>
            have hlow : 3 * (2 ^ h * a) ≤ x := by
              by_contra! hl
              have u : x < 2 ^ (span k) * (3 * (2 ^ h * a)) :=
                hl.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
              exact (not_lt.mpr hstep) (endpoint_small ha big u hc)
            rw [ite_eq_left hlow]
        · split <;> norm_num
  change (∑ x ∈ I, w x) ≤ observe 1 k (k ^ 2) (6 * P) (mask Y E g) + _
  rw [eq]
  refine le_trans ?_ (add_le_add_right hi _)
  rw [← sum_add_distrib]
  have hh := sum_le_sum (s := U) (fun x _ => he x)
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr h1] at hh
  exact hh

end CollatzLocal.Line
end
