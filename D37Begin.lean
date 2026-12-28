module
public import D37BeginVerified
public import D37SafeRows

/-! Both starting schedules, the five rotation checks, the recovered
physical potential and the two guard tables. Only the common prediction
is needed to instantiate the five starting populations. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Begin
open _root_.CollatzLocal.ShiftBatch
open Decode.Packed (paired certificate)

theorem starts (pred : Predicts paired) : Grid.Starts certificate Grid.Ledger.table :=
  verified pred SafeRows.certified

#print axioms starts
end CollatzLocal.Narrow.DensityRoute.Port.Begin
end
