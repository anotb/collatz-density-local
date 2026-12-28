module
public import D37MeanLiteral
import D37MeanPin135
meta import D37MeanPin135

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin134 : Bundle := rowCandidate% make row135 135 1
def row134 := pin134.val 134
theorem edge134 : row134 M = 0 := by decide +kernel
#print axioms edge134
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
