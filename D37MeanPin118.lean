module
public import D37MeanLiteral
import D37MeanPin119
meta import D37MeanPin119

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin118 : Bundle := rowCandidate% make row119 119 1
def row118 := pin118.val 118
theorem edge118 : row118 M = 0 := by decide +kernel
#print axioms edge118
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
