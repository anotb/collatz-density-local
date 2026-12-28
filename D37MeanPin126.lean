module
public import D37MeanLiteral
import D37MeanPin127
meta import D37MeanPin127

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin126 : Bundle := rowCandidate% make row127 127 1
def row126 := pin126.val 126
theorem edge126 : row126 M = 0 := by decide +kernel
#print axioms edge126
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
