module
public import D37MeanLiteral
import D37MeanPin138
meta import D37MeanPin138

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin137 : Bundle := rowCandidate% make row138 138 1
def row137 := pin137.val 137
theorem edge137 : row137 M = 0 := by decide +kernel
#print axioms edge137
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
