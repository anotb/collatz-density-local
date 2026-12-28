module
public import D37MeanLiteral
import D37MeanPin120
meta import D37MeanPin120

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin119 : Bundle := rowCandidate% make row120 120 1
def row119 := pin119.val 119
theorem edge119 : row119 M = 0 := by decide +kernel
#print axioms edge119
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
