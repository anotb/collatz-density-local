module
public import D37MeanLiteral
import D37MeanPin300
meta import D37MeanPin300

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin298 : Bundle := rowCandidate% make row300 300 2
def row298 := pin298.val 298
theorem edge298 : row298 M = 0 := by decide +kernel
#print axioms edge298
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
