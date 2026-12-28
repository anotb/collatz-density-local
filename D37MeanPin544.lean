module
public import D37MeanLiteral
import D37MeanPin546
meta import D37MeanPin546

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin544 : Bundle := rowCandidate% make row546 546 2
def row544 := pin544.val 544
theorem edge544 : row544 M = 0 := by decide +kernel
#print axioms edge544
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
