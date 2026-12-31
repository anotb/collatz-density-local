module
public import D37DeltaIceMeltFive
public import D37DeltaWinterFinalReady
public section
namespace CollatzLocal.Narrow.DensityRoute.Port.IceMeltPrice
open _root_.CollatzLocal.ShiftBatch
set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

theorem supply {E : Finset ℕ} (hi : Stage.fraction 2091 E ≤ 79405339/(100000000*2^24)) :
    ∃ B : Finset ℕ, Stage.fraction 8972 B ≤ 829/(1000*2^762) ∧
      Stage.Physical.Clock.Shift.Gate.Code.Afford (Stage.Target E) B 8972 19534 6881 20410 287 55 :=
  Stage.Physical.Clock.Shift.Gate.Code.Melt.five hi FinalPrice.conditions

#print axioms supply
end CollatzLocal.Narrow.DensityRoute.Port.IceMeltPrice
end
