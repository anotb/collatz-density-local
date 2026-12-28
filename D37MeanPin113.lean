module
public import D37MeanLiteral
import D37MeanPin114
meta import D37MeanPin114

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin113 : Bundle := rowCandidate% make row114 114 1
def row113 := pin113.val 113
theorem edge113 : row113 M = 0 := by decide +kernel
#print axioms edge113
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
