module
public import D37DeltaWinterRebate
public import D37CuspCompare
public section
namespace CollatzLocal.Narrow.DensityRoute.Port.WinterRebate
open _root_.CollatzLocal.ShiftBatch
set_option maxRecDepth 22000
set_option maxHeartbeats 8500000

theorem conditions : Stage.Physical.Clock.Shift.Conditions := by
  obtain ⟨s,hs,ht⟩ := Grid.Ledger.plan (Begin.starts _root_.CollatzLocal.PredictFiber.ready)
  have h := hs.active (Spread.Shift.law_symmetric _root_.CollatzLocal.Dyad.Debit.both_sides)
  exact Spread.Shift.prepare Decode.Packed.certificate
    ⟨Spread.Shift.restore (Spread.Shift.mirrorData s),h.checks,ht⟩

theorem supply {E : Finset ℕ} (hi : Stage.fraction 2091 E ≤ 72565/(100000*2^24)) :
    ∃ B : Finset ℕ, Stage.fraction 8972 B ≤ 52/(100*2^762) ∧
      Stage.Except (Stage.Target E) B 8972 19797 6881 20410 287 55 :=
  five hi conditions

#print axioms conditions
#print axioms supply
end CollatzLocal.Narrow.DensityRoute.Port.WinterRebate
end
