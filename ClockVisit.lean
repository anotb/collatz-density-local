module

public import ClockOpen

/-!
# Visits from the joint score without a time-distribution test

Only the entrance score and positivity of the receiver are required.
The middle estimate starts the centered comparison at generation 119.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens.Level.FixedTime Five Active
set_option exponentiation.threshold 210000
set_option maxRecDepth 8192
attribute [local irreducible] family central total booked Active.clock fine

namespace JointClock

variable {t N : ℕ}

/-- A uniform estimate at the last comparison suffices for a visit. -/
theorem by_estimate (c : Design) (b L : ℕ) (hb : b ≤ 252) (hl : 1200 ≤ L)
    (hd : 0.416 * (d (b+3) : ℝ) ≤ (L:ℝ) - 6 + (c.E:ℝ) + 1)
    (mass : ∀ {A : Finset BWord} {β : BWord → ℝ} {j K : ℕ}, Half.State A β t →
      b ≤ j → j < 253 → d (j+3) ≤ K → K ≤ d (j+4) →
      0.00465 ≤ booked A β t j + pending c A β t j K)
    (h : Joint.Full t) (ht : 1 ≤ t) (hn : 2 ^ L * t ≤ N) :
    Visit c.E 120 N t := by
  rcases lt_or_ge N (2 ^ (150000000 : ℕ) * t) with hh | hh
  · obtain ⟨A,α,hA,hα,hs⟩ := h
    have h₁ := Book.level_low ht hn
    have h₂ := Book.level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hh.le
    have h₃ : (1200 : ℝ) ≤ L := by exact_mod_cast hl
    push_cast at h₂
    obtain ⟨j,hj,a⟩ := date_exists (c := c) (N := N) (t := t)
      (by linarith only [h₁,h₃]) (by linarith only [h₂]) hb (by linarith only [h₁,hd])
    have hw := Joint.state hA hs ht (Book.stopped_weighted hA hα N t)
      (Book.stopped_decreasing hA hα N t) (Book.stopped_seed hA a.level α)
    exact a.visit (by linarith only [h₂]) hA hα ht
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hl)).trans hn)
      (mass hw hj a.index a.low a.high)
  exact Wide.weaken (h.reset ht hh) c.low

end JointClock

namespace Joint
open JointClock

variable {z t N : ℕ}

theorem Full.visit31999 (h : Full t) (ht : 1 ≤ t) (hn : 2 ^ (130000 : ℕ) * t ≤ N) :
    Visit 31999 120 N t := by
  refine by_estimate JointClock.first 125 130000 (by decide) (by decide) ?_ ?_ h ht hn
  · rw [show d (125+3) = 388371 by decide +kernel]
    norm_num [JointClock.first]
  exact fun r hl hu hk hK => JointClock.positive r hl hu hk hK

theorem Full.visit31999_from (h : Full z) (ht : 1 ≤ t) (he : t % 3^2400 = z)
    (hn : 2 ^ (130000 : ℕ) * t ≤ N) : Visit 31999 120 N t :=
  (h.lift he).visit31999 ht hn

#print axioms Full.visit31999
#print axioms Full.visit31999_from

end Joint
end CollatzLocal.Narrow.Fourth
end
