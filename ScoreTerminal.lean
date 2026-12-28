module

public import ScoreCoarse

/-!
# A visit without the prescribed class modulo 3^41

This form uses an absolute receiver score. Restriction to the native
class is needed for the population of prepared addresses, and can
be dispensed with when testing a particular receiver.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Score

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option exponentiation.threshold 200000
set_option maxRecDepth 8192
attribute [local irreducible] family central total booked Active.clock fine mass

variable {A : Finset BWord} {α β : BWord → ℝ} {t z N m : ℕ}

private theorem lower_mass (hA : Seed A) (hw : Weighted A β) (ht : 1 ≤ t) :
    mass A β t 356 ≤ M A β t 0 + 0.745 := by
  have h := first_loss hA hw ht entrance_debit
  rw [fine_at hA β t] at h
  rw [mass]
  exact h

private theorem projected_mass {i q : ℕ} (hA : Seed A) (hw : Weighted A β)
    (hm : Decreasing A β) (t : ℕ) (hi : i ≤ 3) (hq : q ≤ 356) (he : d i = q+2044) :
    B A β t i ≤ mass A β t q := by
  rw [projected hA β t hq,← he]
  exact raw_proj hA hw hm t hi

theorem state (hA : Seed A) (hs : 5.765 ≤ test A α t 356) (ht : 1 ≤ t)
    (hw : Weighted A β) (hm : Decreasing A β)
    (he : ∀ u ∈ A, β u = α u) : Half.State A β t := by
  refine ⟨forecast_laws initiation hA hw hm ht, ?_⟩
  have heq (m : ℕ) : mass A β t m = mass A α t m := by
    rw [mass,mass]
    exact sum_congr rfl fun u hu => by rw [he u hu]
  rw [test,show min 232 356 = 232 by decide,← heq,← heq,← heq,← heq] at hs
  have h₀ := projected_mass hA hw hm t (by decide : 0 ≤ 3) (by decide : 0 ≤ 356)
    start_dates.1
  have h₁ := projected_mass hA hw hm t (by decide : 1 ≤ 3) (by decide : 112 ≤ 356)
    start_dates.2.1
  have h₂ := projected_mass hA hw hm t (by decide : 2 ≤ 3) (by decide : 232 ≤ 356)
    start_dates.2.2.1
  rw [total_zero,forecastPenalty]
  linarith only [hs,h₀,h₁,h₂,lower_mass hA hw ht]

theorem Full.bookings (h : Full t) (ht : 1 ≤ t) (hn : 2 ^ (141667 : ℕ) * t ≤ N)
    (hu : N < 2 ^ (150000000 : ℕ) * t) : Wide.Bookings 80000000 N t := by
  obtain ⟨A,α,hA,hα,hs⟩ := h
  have h₁ := Book.level_low ht hn
  have h₂ := Book.level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hu.le
  push_cast at h₁ h₂
  obtain ⟨j,hj,a⟩ := Wide.date_exists (N := N) (t := t)
    (by linarith only [h₁]) (by linarith only [h₂]) (by decide : 129 ≤ 252)
    (by rw [Half.dates.2.1]; push_cast; linarith only [h₁])
  have hw := state hA hs ht (Book.stopped_weighted hA hα N t)
    (Book.stopped_decreasing hA hα N t) (Book.stopped_seed hA a.level α)
  exact a.bookings hA hα ht ((by norm_num : (0.00465 : ℝ) ≤ 0.022).trans
    (Wide.positive hw hj a.index a.low a.high))

theorem Full.reset (h : Full t) (ht : 1 ≤ t)
    (hn : 2 ^ (150000000 : ℕ) * t ≤ N) : Visit 1959 120 N t := by
  obtain ⟨A,α,hA,hα,hs⟩ := h
  have hw := extendWeight_weighted hA hα
  have hi := extendWeight_inherited hA α
  have hc := state hA hs ht hw (inherited_decreasing hi)
    (fun u hu => extendWeight_eq hA α hu (List.prefix_refl _))
  have hr := Smooth.strip_mass checked_profile hc.laws hi hc.score
  have hl := late_input hA hw hi (forecast_reset_upper initiation hA ht)
    ((by norm_num : (0.004 : ℝ) ≤ 0.006).trans
      (ForecastSetup.restart (hc.laws.controls hc.score) (hc.laws.floor hc.score)))
  exact hr.visit ht hl hn

theorem Full.visit (h : Full t) (ht : 1 ≤ t) (hn : 2 ^ (141667 : ℕ) * t ≤ N) :
    Visit 51999 120 N t := by
  rcases lt_or_ge N (2 ^ (150000000 : ℕ) * t) with hh | hh
  · exact (h.bookings ht hn hh).visit approximation ht
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by decide : 1200 ≤ 141667))).trans hn)
  exact Wide.weaken (h.reset ht hh) (by decide)

theorem Pass.visit (h : Pass m z) (ht : 1 ≤ t) (hl : 112 ≤ m) (hm : m ≤ 356)
    (he : t % 3^(m+2044) = z) (hn : 2 ^ (141667 : ℕ) * t ≤ N) :
    Visit 51999 120 N t :=
  (h.full ht hl hm he).visit ht hn

#print axioms state
#print axioms Full.reset
#print axioms Full.visit
#print axioms Pass.visit

end CollatzLocal.Narrow.Fourth.Score
end
