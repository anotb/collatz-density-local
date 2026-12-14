module

public import Level.Five.PrefixMarkStep

/-!
# Local errors for the Syracuse transform

At a cut after t binary instructions group paths by the number j of ones.
The unused factor is the exact transform at the remaining depth. The
identity below applies even when all letters have already been used.
-/

@[expose] public section

namespace CollatzLocal.Five.Residual
open Finset CollatzPosDens Marked

noncomputable section

def rest {s : ℕ} (x : ResidueGroup s) (t j : ℕ) : ℂ :=
  continuation s t j x (fun _ => 1)

def turn {s : ℕ} (x : ResidueGroup s) (t j : ℕ) : ℂ :=
  fxChar s (-(3 ^ j * (x * (2⁻¹) ^ (t + 1))))

theorem first {s : ℕ} (x : ResidueGroup s) :
    rest x 0 0 = refLawDft s x := by
  simp [rest, continuation, ← dft_one, dft]

theorem finished {s j : ℕ} (x : ResidueGroup s) (t : ℕ) (hj : s ≤ j) :
    rest x t j = 1 := by
  simp [rest, continuation, Nat.sub_eq_zero_of_le hj, shift]

theorem turn_after {s j : ℕ} (x : ResidueGroup s) (t : ℕ) (hj : s ≤ j) :
    turn x t j = 1 := by
  have hz : (3 : ResidueGroup s) ^ s = 0 := by
    exact_mod_cast ZMod.natCast_self (3 ^ s)
  have h : (3 : ResidueGroup s) ^ j = 0 := by
    rw [← Nat.add_sub_of_le hj, pow_add, hz, zero_mul]
  simp [turn, h]

theorem step {s : ℕ} (x : ResidueGroup s) (t j : ℕ) :
    2 * rest x t j = rest x (t + 1) j + turn x t j * rest x (t + 1) (j + 1) := by
  rcases lt_or_ge j s with hj | hj
  · have hv : Bounded (fun _ => 1) := fun _ => by simp
    have he : s - j = s - (j + 1) + 1 := by omega
    have ha : 3 ^ j * (x * 2⁻¹ ^ t) * 2⁻¹ = 3 ^ j * (x * 2⁻¹ ^ (t + 1)) := by
      rw [pow_succ, mul_assoc, mul_assoc]
    have hb : 3 * (3 ^ j * (x * 2⁻¹ ^ (t + 1))) = 3 ^ (j + 1) * (x * 2⁻¹ ^ (t + 1)) := by
      rw [pow_succ' (3 : ResidueGroup s) j, mul_assoc]
    unfold rest continuation turn
    simp only [he]
    have hh := cut_step s (s - (j+1)) (3 ^ j * (x * 2⁻¹ ^ t)) hv
    simp only [ha, hb] at hh
    exact hh
  · rw [finished x t hj, finished x _ hj, turn_after x t hj,
        finished x _ (show s ≤ j+1 by omega)]
    norm_num

/-- Any primitive majorant can be applied at the actual depth of the remainder. -/
theorem price {s : ℕ} {x : ResidueGroup s} (hx : IsUnit x)
    (C : ℕ → ℝ) (h0 : 1 ≤ C 0)
    (h : ∀ d ≤ s, ∀ y : ResidueGroup d, IsUnit y → ‖refLawDft d y‖ ≤ C d)
    (t j : ℕ) : ‖rest x t j‖ ≤ C (s-j) := by
  rcases le_total j s with hj | hj
  · unfold rest
    rw [continuation_eq hj]
    change ‖dft (s-j) _ (fun _ => 1)‖ ≤ _
    rw [dft_one]
    exact h _ (Nat.sub_le s j) _ ((unit_shift hx t).map _)
  · rw [finished x _ hj, Nat.sub_eq_zero_of_le hj, norm_one]
    exact h0

end

end CollatzLocal.Five.Residual
end
