module
public import D37MeanLiteral
import D37MeanPin095
meta import D37MeanPin095

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin94 : Bundle := rowCandidate% make row95 95 1
def row94 := pin94.val 94
theorem edge94 : row94 M = 0 := by decide +kernel
#print axioms edge94
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
