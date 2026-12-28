module
public import D37MeanLiteral
import D37MeanPin116
meta import D37MeanPin116

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin115 : Bundle := rowCandidate% make row116 116 1
def row115 := pin115.val 115
theorem edge115 : row115 M = 0 := by decide +kernel
#print axioms edge115
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
