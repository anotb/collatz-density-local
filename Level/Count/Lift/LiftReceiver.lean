module

public import Level.Count.Lift.Lift
public import Level.Five.BlockTrace

/-!
# Realizing a modular route by a positive inverse path

For an odd inversion the lowest remaining trit first forces `3t+1=2x`.
Cancelling that trit leaves the same congruence for the tail of the word.
The proof keeps the exact shortcut time, both clocks and the stronger
height bound obtained from the ternary denominator.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open CollatzPosDens.Level.FixedTime FourRoute

variable {x y q R C : ℕ} {G : Finset ℕ}

private theorem strip_odd {H : ℕ} (hx : 0 < x)
    (h : 2 ^ C + 3 * H + 3 ^ (R + 1) * y ≡
      2 ^ (C + 1) * x [MOD 3 ^ (q + (R + 1))]) :
    ∃ t, Odd t ∧ 3 * t + 1 = 2 * x ∧
      H + 3 ^ R * y ≡ 2 ^ C * t [MOD 3 ^ (q + R)] := by
  rw [← add_assoc q R 1, pow_succ' (3 : ℕ) (q + R), pow_succ' (3 : ℕ) R,
    pow_succ (2 : ℕ) C, mul_assoc (2 ^ C), mul_assoc (3 : ℕ), add_assoc, ← mul_add] at h
  have hlow : 2 ^ C * 1 ≡ 2 ^ C * (2 * x) [MOD 3] := by
    rw [mul_one]
    have h₁ := h.of_mul_right (3 ^ (q + R))
    exact (Nat.add_modulus_mul_modEq_iff.mp h₁)
  have hstep : 1 ≡ 2 * x [MOD 3] :=
    Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 3 2 by decide).pow_right C) hlow
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add (show 1 ≤ 2 * x by omega)).mp hstep
  refine ⟨t, Nat.odd_iff.mpr (by omega), by omega, ?_⟩
  rw [ht, mul_add (2 ^ C) 1, mul_one, mul_left_comm (2 ^ C) 3] at h
  exact Nat.ModEq.mul_left_cancel' (by decide : (3 : ℕ) ≠ 0)
    (Nat.ModEq.add_left_cancel' _ h)

theorem receiver_of_word (w : BWord) (hx : 0 < x)
    (h : Fold.numerator w + 3 ^ ones w * y ≡
      2 ^ w.length * x [MOD 3 ^ (q + ones w)]) :
    ∃ z, z ≡ y [MOD 3 ^ q] ∧ tmap^[w.length] z = x ∧
      Trace x z (ones w) w.length ∧ 3 ^ ones w * z ≤ 2 ^ w.length * x := by
  induction w generalizing x with
  | nil =>
    simp only [Fold.numerator, ones_nil, pow_zero, one_mul, zero_add, List.length_nil,
      add_zero] at h
    exact ⟨x, h.symm, rfl, Trace.refl hx, by simp⟩
  | cons b w ih =>
    cases b
    · have he : ones (false :: w) = ones w := by simp [ones]
      rw [Fold.numerator, he, List.length_cons, pow_succ, mul_assoc] at h
      obtain ⟨z, hz, hm, ht, hu⟩ := ih (by positivity : 0 < 2 * x) h
      have step : Trace x (2 * x) 0 1 := by
        simpa only [pow_one, zero_add] using (Trace.refl hx).doubles 1
      rw [he, List.length_cons]
      refine ⟨z, hz, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hm, tmap_two_mul]
      · simpa only [zero_add, add_comm 1] using step.trans ht
      · rw [pow_succ, mul_assoc]
        exact hu
    · have he : ones (true :: w) = ones w + 1 := by simp [ones]
      rw [Fold.numerator, he, List.length_cons] at h
      obtain ⟨t, ho, heq, hc⟩ := strip_odd hx h
      obtain ⟨z, hz, hm, ht, hu⟩ := ih ho.pos hc
      have step : Trace x t 1 1 :=
        (Trace.refl hx).letter (d := 1) (by decide) ho (by simpa only [pow_one] using heq)
      rw [he, List.length_cons]
      refine ⟨z, hz, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hm]
        exact tmap_of_step (b := true) (by simp) (fun _ => heq)
      · simpa only [add_comm 1] using step.trans ht
      · rw [pow_succ' (3 : ℕ), mul_assoc, pow_succ, mul_assoc]
        exact (Nat.mul_le_mul_left 3 hu).trans (by
          rw [mul_left_comm]
          exact Nat.mul_le_mul_left _ (by omega))

theorem Routed.receiver (h : Routed G q R C x) (hx : 0 < x) :
    ∃ z, 0 < z ∧ z % 3 ^ q ∈ G ∧ tmap^[C] z = x ∧
      Trace x z R C ∧ 3 ^ R * z ≤ 2 ^ C * x := by
  obtain ⟨w, rfl, rfl, y, hy, hb, hc⟩ := h
  obtain ⟨z, hz, hm, ht, hu⟩ := receiver_of_word w hx hc
  have hz' : z % 3 ^ q = y := (show z % 3 ^ q = y % 3 ^ q from hz).trans
    (Nat.mod_eq_of_lt hb)
  exact ⟨z, ht.pos, hz'.symm ▸ hy, hm, ht, hu⟩

end CollatzLocal.Narrow
end
