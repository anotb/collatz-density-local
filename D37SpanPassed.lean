module
public import D37NoisePassed
public import D37SpanBand
public import Level.Five.GateNarrowArcSweep

/-! The 19 bands from 800 to 1233 require no spectral hypothesis.
The tail from 1429 to 1560 is handled separately. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
open Hulls _root_.CollatzLocal NoiseRaw
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
set_option exponentiation.threshold 6000

def Middle (xs : List NoiseRaw.Row) : Prop :=
  ∀ r : ℕ, 46 ≤ r → r < 65 → UnitTest r (line (recordAt xs r))

def Rest (xs : List NoiseRaw.Row) : Prop :=
  ∀ r < 72, (r < 46 ∨ 65 ≤ r) → UnitTest r (line (recordAt xs r))

def OpenBands : Prop := Rest set20 ∧ Rest set21

theorem priced_middle {xs : List NoiseRaw.Row} (h : SlideRaw.PaidBands xs)
    (g : SlideRaw.Three xs) : Middle xs := by
  intro r hl hr
  rcases lt_or_ge r 62 with hu|hu
  · exact middle_band _root_.CollatzLocal.Narrow.Trace.arc_cover hl hu xs (h r hl hu)
  exact extra_band _root_.CollatzLocal.Narrow.Trace.arc_cover hu hr g

theorem both_middle : Middle set20 ∧ Middle set21 :=
  ⟨priced_middle SlideRaw.paid.1 SlideRaw.additional.1,
    priced_middle SlideRaw.paid.2 SlideRaw.additional.2⟩

theorem finish_wave {xs : List NoiseRaw.Row} (h : Rest xs) (m : Middle xs) :
    Short xs := by
  intro r hr
  by_cases hc : r < 46 ∨ 65 ≤ r
  · exact h r hr hc
  exact m r (by omega) (by omega)

theorem restore (h : OpenBands) : Frequency :=
  ⟨finish_wave h.1 both_middle.1,finish_wave h.2 both_middle.2⟩

theorem both_noise (h : OpenBands) : ∀ j : ℕ, j=20 ∨ j=21 → Noise (datum j) :=
  two (restore h)

#print axioms both_middle
#print axioms restore
#print axioms both_noise
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
end
