module

public import Level.Count.Main.FinishGain
public import Level.Count.Transform.BridgeEight

/-!
# The count from the unmarked estimate and the two clock estimates

The inputs cover small skips by checking individual frequencies. For
larger skips a binomial average interpolates between 20 anchor estimates.
-/

@[expose] public section
namespace CollatzLocal.Narrow.FinishGain
open PowerLocal CollatzPosDens LiftReplay

theorem assemble (h₀ : Span 0 60) (h₁ : Bridge.Eight)
    (h₂ : PowerPath.Family 128 270 300 190 44) (h₃ : Bridge.OuterCase)
    (ha : ArcCover) (hd : DelayRows 525) (N : ℕ) :
    ⌊(1 / 2 ^ (414806 : ℕ) : ℚ) * N⌋₊ ≤ (Five.clockBand N).card := by
  have hp := (h₀.short.join (Bridge.strideEight h₁ h₂ h₃)).early
  have h := Relax.profile hp
  obtain ⟨G, F, hg, hG, loss, good⟩ :=
    select600_of_profiles h.primitive ha hd h.offers
  exact short_count NewTree.certificate (Optimized.mixed398 hg hG loss)
    (fun y hy => (good y hy).2) N

end CollatzLocal.Narrow.FinishGain
end
