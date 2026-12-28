module
public import D37MeanLiteral
import D37MeanPin528
meta import D37MeanPin528

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin526 : Bundle := rowCandidate% make row528 528 2
def row526 := pin526.val 526
theorem edge526 : row526 M = 0 := by decide +kernel
#print axioms edge526
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
