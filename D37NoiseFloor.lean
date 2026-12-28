module
public import D37NoiseApprove
public import D37NoiseRawJoin

/-! Two fixed tests on the terminal clock transforms. Each test is uniform
over primitive frequencies at the displayed conductor exponents. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
open _root_.CollatzLocal NoiseRaw
noncomputable section
set_option maxHeartbeats 8500000
set_option maxRecDepth 32768
set_option exponentiation.threshold 7000

theorem paid20 : Receipts (datum 20) set20 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,all20,?_⟩
  rw [steps,sum20]
  decide +kernel

theorem paid21 : Receipts (datum 21) set21 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,all21,?_⟩
  rw [steps,sum21]
  decide +kernel

def Clocks : Prop := Tests set20 ∧ Tests set21

theorem both (h : Clocks) : ∀ j : ℕ, j=20 ∨ j=21 → Noise (datum j) := by
  intro j hj
  refine priced_noise hj ?_
  rcases hj with rfl|rfl
  · exact priced (covers (Or.inl rfl)) paid20 h.1
  exact priced (covers (Or.inr rfl)) paid21 h.2

#print axioms paid20
#print axioms paid21
#print axioms both
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Hulls
end
