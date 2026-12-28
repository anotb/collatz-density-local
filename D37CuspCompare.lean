module
public import D37StageShiftVerified
public import D37Begin
public import D37PredictReady

/-! The predictions are shared by all five launch schedules. Their verified
starts give the comparison for each set appearing in the counting proof. -/
public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Cusp
open _root_.CollatzLocal.ShiftBatch
open _root_.CollatzLocal.PredictFiber
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

theorem comparisons : ∀ E, Stage.Comparisons (Stage.Target E) :=
  fun E => Grid.Ledger.comparisons (Begin.starts _root_.CollatzLocal.PredictFiber.ready) (Stage.Target E)

#print axioms comparisons
end CollatzLocal.Narrow.DensityRoute.Port.Cusp
end
