module
public import D37LiteData

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Lite
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000


theorem small2 : pack (coarseCheck ledger 2) 1 (ledger.top 2) = true := by decide +kernel

#print axioms small2

end CollatzLocal.Narrow.DensityRoute.Port.Lite
end
