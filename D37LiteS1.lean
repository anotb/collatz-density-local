module
public import D37LiteData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Lite
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


theorem small1 : pack (coarseCheck ledger 1) 1 (ledger.top 1) = true := by decide +kernel

#print axioms small1

end CollatzLocal.Narrow.DensityRoute.Port.Lite
end
