module
public import D37MeanLiteral
import D37MeanPin085
meta import D37MeanPin085

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin84 : Bundle := rowCandidate% make row85 85 1
def row84 := pin84.val 84
theorem edge84 : row84 M = 0 := by decide +kernel
#print axioms edge84
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
