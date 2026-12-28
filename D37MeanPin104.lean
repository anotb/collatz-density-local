module
public import D37MeanLiteral
import D37MeanPin105
meta import D37MeanPin105

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin104 : Bundle := rowCandidate% make row105 105 1
def row104 := pin104.val 104
theorem edge104 : row104 M = 0 := by decide +kernel
#print axioms edge104
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
