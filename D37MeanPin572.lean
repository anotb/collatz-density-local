module
public import D37MeanLiteral
import D37MeanPin574
meta import D37MeanPin574

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin572 : Bundle := rowCandidate% make row574 574 2
def row572 := pin572.val 572
theorem edge572 : row572 M = 0 := by decide +kernel
#print axioms edge572
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
