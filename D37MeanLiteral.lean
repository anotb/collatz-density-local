module
public import D37MeanLink

/-! Only the numerical candidate is exported. Importing a later checkpoint
does not need the implementation of each earlier candidate. -/
public meta section
open Lean Elab Term

elab "rowCandidate% " stx:term : term <= ty => do
  withoutExporting do
    let value ← elabTerm (← (`(eval% $stx))) ty
    return value

end

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
theorem begin_trace : actual 588 = source0 := origin
#print axioms begin_trace
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
