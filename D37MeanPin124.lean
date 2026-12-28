module
public import D37MeanLiteral
import D37MeanPin125
meta import D37MeanPin125

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin124 : Bundle := rowCandidate% make row125 125 1
def row124 := pin124.val 124
theorem edge124 : row124 M = 0 := by decide +kernel
#print axioms edge124
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
