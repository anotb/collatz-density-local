module

public import WideFlow

/-!
# A uniform visit for the padded receiver

A single prepared low row is sufficient at every height with
N/t at least 2^141667. No further clock or ticket test is required.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Wide

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option exponentiation.threshold 200000
set_option maxRecDepth 8192
attribute [local irreducible] family central total booked Active.clock pending Book.stopped

variable {A : Finset BWord} {α : BWord → ℝ} {z t N : ℕ}

theorem bookings (hn : 2 ^ (141667 : ℕ) * t ≤ N)
    (hu : N < 2 ^ (150000000 : ℕ) * t)
    (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (hs : HighFine A α t) : Bookings 80000000 N t := by
  have ht := hs.1
  have h₁ := Book.level_low ht hn
  have h₂ := Book.level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hu.le
  push_cast at h₁ h₂
  obtain ⟨j,hj,a⟩ := date_exists (N := N) (t := t)
    (by linarith only [h₁]) (by linarith only [h₂]) (by decide : 129 ≤ 252)
    (by rw [Half.dates.2.1]; push_cast; linarith only [h₁])
  have hw := Half.state hA hs (Book.stopped_weighted hA hα N t)
    (Book.stopped_decreasing hA hα N t) (Book.stopped_seed hA a.level α)
  exact a.bookings hA hα ht ((by norm_num : (0.00465 : ℝ) ≤ 0.022).trans
    (positive hw hj a.index a.low a.high))

theorem weaken {E J : ℕ} (h : Visit E J N t) {F : ℕ} (he : E ≤ F) : Visit F J N t := by
  obtain ⟨V,hm,hv⟩ := h
  refine ⟨V,hm,fun v ha => ?_⟩
  obtain ⟨a,b,c,d,e,f⟩ := hv v ha
  exact ⟨a,b,c,d,e,f.trans (sub_le_sub_right (Nat.cast_le.mpr he) _)⟩

theorem visit_from (hz : Ready z) (ht : 1 ≤ t) (he : t % 3^2400 = z)
    (hn : 2 ^ (141667 : ℕ) * t ≤ N) : Visit 51999 120 N t := by
  rcases lt_or_ge N (2 ^ (150000000 : ℕ) * t) with hh | hh
  · obtain ⟨A,α,hA,hα,hs⟩ := hz.lift_score ht he
    exact (bookings hn hh hA hα hs).visit approximation ht
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by decide : 1200 ≤ 141667))).trans hn)
  exact weaken (hz.reset_visit ht he hh) (by decide)

theorem visit (hz : Ready z) (ht : 1 ≤ t) (he : t % 3^2400 = z)
    (hn : 2 ^ (196641 : ℕ) * t ≤ N) : Visit 51999 120 N t :=
  visit_from hz ht he ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (by decide : 141667 ≤ 196641))).trans hn)

#print axioms bookings
#print axioms visit_from
#print axioms visit

end CollatzLocal.Narrow.Fourth.Wide
end
