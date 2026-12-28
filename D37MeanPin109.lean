module
public import D37MeanLiteral
import D37MeanPin110
meta import D37MeanPin110

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin109 : Bundle := rowCandidate% make row110 110 1
def row109 := pin109.val 109
theorem edge109 : row109 M = 0 := by decide +kernel
#print axioms edge109
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
