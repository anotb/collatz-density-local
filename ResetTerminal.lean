module

public import FourthTerminal
public import ResetFlow

/-!
# The sharp clock above the 150-million-bit threshold

The old four-date renewal and a smoothed comparison from generation
101 give the late estimate for every representative. Only the
intermediate-height bookings and the density approximation remain
in the all-height implication.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192
attribute [local irreducible] upperFine restrictNative fine family

variable {t z N : ℕ}

theorem checked_profile : Relax.Profile :=
  Relax.profile (PowerLocal.lower.short.join
    (Bridge.strideEight TwinClaim.eight PowerPath.longFamily (@PowerGuard.outer39))).early

theorem reset_mass {A : Finset BWord} {α : BWord → ℝ} (hA : Seed A)
    (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) (hh : HighFine A α t) : StripMass t (family A 246) := by
  obtain ⟨ht, ha, hs⟩ := hh
  have hw := extendWeight_weighted hA hα
  have hi := extendWeight_inherited hA α
  have hm := inherited_decreasing hi
  have h := forecast_laws initiation hA hw hm ht
  have he : ∀ u ∈ A, extendWeight A α u = α u :=
    fun u hu => extendWeight_eq hA α hu (List.prefix_refl _)
  have hscore := congrArg (fun F : ResidueGroup 2400 → ℝ =>
    nativeScore (restrictNative F) (upperFine t)) (fine_congr he)
  exact Smooth.strip_mass checked_profile h hi
    (entrance hA hw hm ht ha (hs.trans_eq hscore.symm) entrance_debit)

/-- No upper bound on N and no return-time assumption on the receiver. -/
theorem Ready.reset_visit (hz : Ready z) (ht : 1 ≤ t) (he : t % 3 ^ 2400 = z)
    (hN : 2 ^ (150000000 : ℕ) * t ≤ N) : Visit 1959 120 N t := by
  obtain ⟨A, α, hA, hα, hs⟩ := hz.lift_score ht he
  exact (reset_mass hA hα hs).visit ht
    (forecast_late initiation hA hα ht hs.2.1 hs.2.2) hN

theorem terminal_of_middle (ha : Approximation 80000000) (hm : MiddleBookings) :
    Terminal 1959 120 := by
  intro z hz t ht he N hN
  have ht' : 1 ≤ t := le_trans (by decide) ht
  rcases lt_or_ge N (2 ^ (150000000 : ℕ) * t) with hn | hn
  · obtain ⟨A, α, hA, hα, hs⟩ := hz.lift_score ht' he
    exact (hm A α t hA hα hs N hN hn).visit ha ht' hN
  exact hz.reset_visit ht' he hn

#print axioms checked_profile
#print axioms reset_mass
#print axioms Ready.reset_visit
#print axioms terminal_of_middle

end CollatzLocal.Narrow.Fourth
end
