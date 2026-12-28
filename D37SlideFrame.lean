module
public import Level.Five.GateNarrowArcSparse

/-! Continue a count-restricted transform for a specified number of
marks past the primitive conductor. The cut is in count, not in time. -/
@[expose] public section
namespace CollatzLocal.Narrow.Slide
open Finset CollatzPosDens Five.Residual
noncomputable section
set_option maxHeartbeats 1800000

variable {s l H : ℕ} {x : ResidueGroup s} {F : ℕ → ℕ → ℂ}

structure Frame (x : ResidueGroup s) (l H : ℕ) (F : ℕ → ℕ → ℂ) : Prop where
  step : ∀ t j, j < s+l → 2 * F t j = F (t+1) j + turn x t j * F (t+1) (j+1)
  bound : ∀ t j, j ≤ s+l → ‖F t j‖ ≤ 1
  tail : ∀ t, H < t → ∀ j, j < s → ‖F t j‖ ≤ steepBound (s-j)

theorem red_pow {d : ℕ} (hd : d ≤ s) (t : ℕ) :
    residueReduction hd ((2:ResidueGroup s)⁻¹ ^ t) = 2⁻¹ ^ t := by
  have h := congrArg (residueReduction hd) (two_pow_mul_inv_two_pow s t)
  rw [map_mul,map_pow,map_ofNat,map_one] at h
  rw [← one_mul (residueReduction hd _), ← two_pow_mul_inv_two_pow d t,
    mul_right_comm, h, one_mul]

theorem char_lower {d j : ℕ} (e : d+j = s) (y : ResidueGroup s) :
    fxChar s (3^j*y) = fxChar d (residueReduction (by omega : d ≤ s) y) := by
  subst s
  exact fxChar_three_pow_mul _ _ _

theorem turn_grid (x : ResidueGroup s) (r j : ℕ) (hj : j ≤ s) (t k : ℕ) :
    turn x (r+t) (j+k) = turn (gridFreq x r j) t k := by
  rw [turn,turn,gridFreq,pow_add (3:ResidueGroup s),mul_assoc,
    ← mul_neg,char_lower (Nat.sub_add_cancel hj), Nat.add_assoc, pow_add, ← mul_assoc x]
  rw [map_neg (residueReduction _),map_mul (residueReduction _),map_pow,map_ofNat,
    map_mul (residueReduction _),red_pow]

theorem Frame.move (h : Frame x l H F) (r j : ℕ) (hj : j ≤ s) :
    Frame (gridFreq x r j) l H (fun t k => F (r+t) (j+k)) := by
  constructor
  · intro t k hk
    simpa only [Nat.add_assoc,turn_grid x r j hj t k] using
      h.step (r+t) (j+k) (by omega)
  · intro t k hk
    exact h.bound _ _ (by omega)
  intro t ht k hk
  rw [Nat.sub_sub]
  exact h.tail (r+t) (by omega) (j+k) (by omega)

theorem Frame.half (h : Frame x l H F) (t j : ℕ) (hj : j < s+l) :
    2 * ‖F t j‖ ≤ ‖F (t+1) j‖ + ‖F (t+1) (j+1)‖ := by
  have hh := norm_add_le (F (t+1) j) (turn x t j * F (t+1) (j+1))
  rwa [← h.step t j hj,norm_mul,Complex.norm_ofNat,norm_mul,
    turn,fxChar_norm_eq_one,one_mul] at hh

#print axioms Frame.move
#print axioms Frame.half
end
end CollatzLocal.Narrow.Slide
end
