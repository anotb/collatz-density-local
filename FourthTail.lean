module

public import Level.Five.GateNarrowFourthRoute
public import Level.Five.GateNarrowThirdSignedVisit

/-!
# A signed terminal window at every representative of a ready address

Only the two score coordinates use the reduction modulo 3^2400.
The signed late comparison gives a stronger estimate than the one
required by the 1959 clock, with no upper bound on N.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option exponentiation.threshold 2500
set_option maxRecDepth 6144

attribute [local irreducible] upperFine restrictNative Active.fine

variable {z t N E J : ℕ}

theorem Ready.lift_score (hz : Ready z) (ht : 1 ≤ t) (he : t % 3 ^ 2400 = z) :
    ∃ (A : Finset BWord) (α : BWord → ℝ), Active.Seed A ∧
      (∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) ∧ HighFine A α t := by
  subst z
  obtain ⟨_, A, α, hA, hα, _, ha, hs⟩ := hz
  rw [upper_mod] at hs
  rw [Nat.mod_mod_of_dvd t (pow_dvd_pow 3 (by decide : 41 ≤ 2400))] at ha
  exact ⟨A, α, hA, hα, ht, ha, hs⟩

theorem Ready.signed_tail (hz : Ready z) (ht : 1 ≤ t) (he : t % 3 ^ 2400 = z)
    (hN : 2 ^ (1000000000 : ℕ) * t ≤ N) : Third.Signed.Visits N t := by
  obtain ⟨A, α, hA, hα, _, ha, hs⟩ := hz.lift_score ht he
  have hp := Relax.profile (PowerLocal.lower.short.join
    (Bridge.strideEight TwinClaim.eight PowerPath.longFamily (@PowerGuard.outer39))).early
  apply Third.Signed.late_visits ht (forecast_late hp.initiate hA hα ht ha hs)
  have h := late_level_of_ratio (m := 999999998) (d := 1000000000) ht hN (by decide)
  exact_mod_cast h

private theorem positive_cutoff {d : ℕ} (ht : 1 ≤ t) (hN : 2 ^ d * t ≤ N) :
    0 < N :=
  (Nat.mul_pos (Nat.two_pow_pos d) ht).trans_le hN

/-- Every nonnegative clock allowance and every fee from 81 upward work here. -/
theorem Ready.tail_visit (hz : Ready z) (ht : 1 ≤ t) (he : t % 3 ^ 2400 = z)
    (hN : 2 ^ (1000000000 : ℕ) * t ≤ N) (hJ : 81 ≤ J) : Visit E J N t := by
  obtain ⟨V, hm, hv⟩ := hz.signed_tail ht he hN
  have hpos := positive_cutoff ht hN
  refine ⟨V, (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hJ)).trans hm, ?_⟩
  intro v hmem
  obtain ⟨hw, hex⟩ := hv v hmem
  obtain ⟨hlo, hhi⟩ := hw.weights hpos ht
  have ht' : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  exact ⟨hw.valid, hw.last, hw.offset, by linarith only [hlo, ht'],
    by linarith only [hhi, ht'], by linarith only [hex, Nat.cast_nonneg (α := ℝ) E]⟩

#print axioms Ready.lift_score
#print axioms Ready.signed_tail
#print axioms Ready.tail_visit

end CollatzLocal.Narrow.Fourth
end

