module
public import D37MeanLiteral
import D37MeanPin107
meta import D37MeanPin107

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin106 : Bundle := rowCandidate% make row107 107 1
def row106 := pin106.val 106
theorem edge106 : row106 M = 0 := by decide +kernel
#print axioms edge106
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
