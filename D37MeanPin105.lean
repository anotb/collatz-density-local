module
public import D37MeanLiteral
import D37MeanPin106
meta import D37MeanPin106

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin105 : Bundle := rowCandidate% make row106 106 1
def row105 := pin105.val 105
theorem edge105 : row105 M = 0 := by decide +kernel
#print axioms edge105
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
