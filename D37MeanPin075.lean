module
public import D37MeanLiteral
import D37MeanPin107
meta import D37MeanPin107

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin75 : Bundle := rowCandidate% make row107 107 32
def row75 := pin75.val 75
theorem edge75 : row75 M = 0 := by decide +kernel
#print axioms edge75
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
