module

public import JointPrice
import all Level.Five.GateNarrowActivePair

/-!
# A lower entrance threshold for every positive receiver

The first two windows together cost at most 0.638575. The existing
forecast needs 5.02 after charging these windows. The resulting test
uses all 2400 trits but does not prescribe a class modulo 3^41.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Joint

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active
open Score (test mass projected)

set_option exponentiation.threshold 200000
set_option maxRecDepth 8192
attribute [local irreducible] family central total booked Active.clock fine mass

variable {A : Finset BWord} {α β : BWord → ℝ} {t z N : ℕ}

def Full (t : ℕ) : Prop :=
  ∃ (A : Finset BWord) (α : BWord → ℝ), Seed A ∧ (∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) ∧
    5.658575 ≤ test A α t 356

theorem Full.lift (h : Full z) (he : t % 3^2400 = z) : Full t := by
  obtain ⟨A,α,hA,hα,hs⟩ := h
  exact ⟨A,α,hA,hα,hs.trans_eq (Score.test_precise hA α (by decide : 112 ≤ 356) le_rfl he)⟩

theorem lower_mass (hA : Seed A) (hw : Weighted A β) (ht : 1 ≤ t) :
    mass A β t 356 ≤ M A β t 0 + 0.638575 := by
  rw [← sub_le_iff_le_add', mass, initial_hist hA β t, first_hist hA β t,
    ← sum_sub_distrib]
  refine le_trans ?_ debit
  rw [mul_sum]
  have hq : 356 ≤ nextQ 0 := first_q.symm.trans_le (cur_le_next (by decide))
  have hd : d (0 + 2) - d 0 ≤ 356 := by decide +kernel
  refine sum_le_sum fun S _ => ?_
  rw [← residueAvg_sub]
  refine (residueAvg_mono (g := fun x => 0.376 * (refDensity 356 x - law 0 2 356 S x))
    fun x => ?_).trans_eq ?_
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (hist_cap hA hw ht (by decide) hq S x)
      (sub_nonneg.mpr (law_le_ref (by decide) hd S x))
  rw [select_avg_scale, residueAvg_sub, residueAvg_refDensity,
    average_law (j := 0) (n := 2) (by decide) hd S]

private theorem projected_mass {i q : ℕ} (hA : Seed A) (hw : Weighted A β)
    (hm : Decreasing A β) (t : ℕ) (hi : i ≤ 3) (hq : q ≤ 356) (he : d i = q+2044) :
    B A β t i ≤ mass A β t q := by
  rw [projected hA β t hq,← he]
  exact raw_proj hA hw hm t hi

theorem state (hA : Seed A) (hs : 5.658575 ≤ test A α t 356) (ht : 1 ≤ t)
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

theorem Full.visit_from (h : Full z) (ht : 1 ≤ t) (he : t % 3^2400 = z)
    (hn : 2 ^ (141667 : ℕ) * t ≤ N) : Visit 51999 120 N t :=
  (h.lift he).visit ht hn

#print axioms Full.lift
#print axioms lower_mass
#print axioms state
#print axioms Full.reset
#print axioms Full.visit
#print axioms Full.visit_from

end CollatzLocal.Narrow.Fourth.Joint
end
