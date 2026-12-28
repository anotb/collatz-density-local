module
public import D37LiteS0
public import D37LiteS1
public import D37LiteS2

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Lite
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


theorem large : pack (fineCheck ledger) 0 (peak+1) = true := by decide +kernel
theorem ready : Ready ledger peak := by
  refine ⟨legalAll,first,?_,large⟩
  intro i hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl
  · exact small0
  · exact small1
  · exact small2

#print axioms large
#print axioms ready

end CollatzLocal.Narrow.DensityRoute.Port.Lite
end
