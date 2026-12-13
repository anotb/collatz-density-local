module

public import Level.Growth.Choices
import all Level.Five.PriceMoment

/-!
# Splitting a move into low and high positions

The rows for the low positions need only have the correct residue.
The remaining integer discrepancy translates the high positions by
an amount that can depend on the entire pattern of low marks.
-/

@[expose] public section
namespace FourRoute.Wide
open Route.Moment (Marks)

private theorem peel {m : ℕ} {a b w : ℤ}
    (h : a ≡ b + 2 * w [ZMOD (2 : ℤ) ^ (m + 1)]) :
    ∃ u, a = b + 2 * u ∧ u ≡ w [ZMOD (2 : ℤ) ^ m] := by
  obtain ⟨k, hk⟩ := h.dvd
  refine ⟨w - 2 ^ m * k, ?_, Int.modEq_iff_dvd.mpr ⟨k, by ring⟩⟩
  rw [pow_succ] at hk
  linear_combination -hk

/-- The first m positions cost one apiece. After the last mark the
remaining choices may have any common offset. -/
theorem Choices.prepend {m n r d : ℕ} {c : ℕ → ℤ} {R : ℕ → ℤ → Prop}
    (hc : ∀ i, Odd (c i))
    (h : ∀ j ≤ m, ∀ w, Marks c m j w →
      ∃ a, a ≡ w [ZMOD (2 : ℤ) ^ m] ∧
        Choices n r d (fun k u => R (j + k) (a + 2 ^ m * u))) :
    Choices (m+n) (m+r) (m+d) R := by
  induction m generalizing c R with
  | zero =>
    obtain ⟨a, _, hs⟩ := h 0 le_rfl 0 ⟨fun _ => 0, by simp⟩
    rw [zero_add, zero_add, zero_add]
    exact Choices.map a hs (by simp)
  | succ m ih =>
    rw [Nat.succ_add, Nat.succ_add, Nat.succ_add]
    refine Choices.bit (p := 1) (hc 0) ?_ ?_
    · apply ih hc
      intro j hj w hw
      obtain ⟨a, ha, hs⟩ := h j (by omega) _ (no_mark hw)
      obtain ⟨l, hl, hh⟩ := peel (b := 0) (by simpa only [zero_add] using ha :
        a ≡ 0 + 2 * w [ZMOD (2 : ℤ) ^ (m + 1)])
      refine ⟨l, hh, hs.mono ?_⟩
      intro k u hu
      rwa [hl, zero_add, pow_succ', mul_assoc, ← mul_add] at hu
    · apply ih (c := fun i => c (i+1)) (fun i => hc (i+1))
      intro j hj w hw
      obtain ⟨a, ha, hs⟩ := h (j+1) (by omega) _ (first_mark hw)
      obtain ⟨l, hl, hh⟩ := peel ha
      refine ⟨l, hh, hs.mono ?_⟩
      intro k u hu
      rwa [hl, pow_succ', mul_assoc, add_assoc (c 0), ← mul_add,
        show j + 1 + k = j + k + 1 by omega] at hu

end FourRoute.Wide
end
