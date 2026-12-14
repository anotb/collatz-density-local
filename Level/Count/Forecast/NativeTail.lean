module

public import Level.Dyadic.Bin

/-!
# Uniform offset tail for the unseen bits

The elementary function 4/(x+2) dominates the two-child average for x ≥ 2.
This gives a length-independent bound, even for the last possible suffix.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime

noncomputable def nativeAvg (n : ℕ) (f : BWord → ℝ) : ℝ :=
  (∑ w ∈ allWords n, f w) / 2 ^ n

theorem nativeAvg_const (n : ℕ) (c : ℝ) : nativeAvg n (fun _ => c) = c := by
  rw [nativeAvg, sum_const, card_allWords, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem nativeAvg_mono {n : ℕ} {f g : BWord → ℝ}
    (h : ∀ w ∈ allWords n, f w ≤ g w) :
    nativeAvg n f ≤ nativeAvg n g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem nativeAvg_step (n : ℕ) (f : BWord → ℝ) :
    nativeAvg (n+1) f =
      (nativeAvg n (fun w => f (false :: w)) + nativeAvg n (fun w => f (true :: w))) / 2 := by
  have hinj : Function.Injective (fun p : Bool × BWord => p.1 :: p.2) := by
    intro p q h
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 h.2
  rw [nativeAvg, allWords, sum_image hinj.injOn, sum_product, Fintype.sum_bool, pow_succ,
    nativeAvg, nativeAvg, ← add_div, div_div, add_comm]

noncomputable def nativeOver (x : ℝ) (w : BWord) : ℝ :=
  if x < (boff w : ℝ) then 1 else 0

theorem nativeOver_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    nativeAvg n (nativeOver x) ≤ 4 / (x + 2) := by
  induction n generalizing x with
  | zero =>
    simp only [nativeAvg, allWords, sum_singleton, nativeOver, boff, Rat.cast_zero,
      ite_eq_right (not_lt.mpr hx), pow_zero, div_one]
    positivity
  | succ n ih =>
    rcases le_total x 2 with hl | hl
    · calc
        _ ≤ nativeAvg (n+1) (fun _ => 1) :=
          nativeAvg_mono (fun w _ => by unfold nativeOver; split <;> norm_num)
        _ ≤ _ := by rw [nativeAvg_const, le_div_iff₀ (by positivity)]; linarith
    have h0 : (fun w => nativeOver x (false :: w)) = nativeOver (2*x) := by
      funext w
      norm_num [nativeOver, boff]
      split_ifs <;> first | rfl | linarith
    have h1 : (fun w => nativeOver x (true :: w)) = nativeOver ((2*x-1)/3) := by
      funext w
      norm_num [nativeOver, boff]
      split_ifs <;> first | rfl | linarith
    rw [nativeAvg_step, h0, h1]
    refine (div_le_div_of_nonneg_right (add_le_add (ih (show 0 ≤ 2*x by positivity))
      (ih (show 0 ≤ (2*x-1)/3 by linarith))) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [show (2*x-1)/3 + 2 = (2*x+5)/3 by ring]
    field_simp
    linarith only [hl]

theorem nativeOver_cap (n : ℕ) :
    nativeAvg n (nativeOver 8192) ≤ 1/2000 :=
  (nativeOver_le n (by norm_num : (0 : ℝ) ≤ 8192)).trans (by norm_num)

end CollatzLocal.Narrow
end
