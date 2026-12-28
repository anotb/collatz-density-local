module
public import D37NoiseFloor
public import D37NoiseHybrid

/-! The 144 remaining estimates involve only the first 72 bands.
The profile, guard, count prices and tail are accounted for. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
open Hulls _root_.CollatzLocal NoiseRaw
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 6000

theorem room20 : room (datum 20) set20 := by
  rw [room,steps,sum20]
  decide +kernel

theorem room21 : room (datum 21) set21 := by
  rw [room,steps,sum21]
  decide +kernel

def Frequency : Prop := Short set20 ∧ Short set21

theorem two (h : Frequency) : ∀ j : ℕ, j=20 ∨ j=21 → Noise (datum j) := by
  intro j hj
  refine noise_of_bands (rows_checked j (by omega)) (budget_bands hj ?_)
  rcases hj with rfl|rfl
  · exact transferred (covers (Or.inl rfl)) paid20 room20 h.1
  exact transferred (covers (Or.inr rfl)) paid21 room21 h.2

#print axioms room20
#print axioms room21
#print axioms two
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Tail
end
