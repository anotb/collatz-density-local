module
public import D37SlopeReduce
public import D37SlopePanel

/-! Sum on the same signed residue at every remaining depth. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Slope
open Finset _root_.CollatzLocal.Five CollatzPosDens CollatzPosDens.Level.FixedTime
open _root_.CollatzLocal Hulls NoiseRaw
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 50000

variable {r a : ℕ} {x : Z}

theorem profile (hr : r < 20) : Charge r := by
  intro z hz hu
  exact VectorRoot.Sweep.Panel.slopes r hr z hz hu

theorem shared (hr : r < 20)
    (ha : mesh r < a) (hb : a ≤ mesh (r+1)) (hx : IsUnit x) :
    (∑ i ∈ Twice.slots r, (SlopeRaw.t r (PremiumRaw.start r+1-i):ℝ)*Twice.part x a r i ^2) ≤
      (SlopeRaw.cap r : ℝ) := by
  exact shared_of (x:=x) (r:=r) (a:=a) hr (profile hr) ha hb hx

#print axioms profile
#print axioms shared
end
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Fluctuation.Slope
end
