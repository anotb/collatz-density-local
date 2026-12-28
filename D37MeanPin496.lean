module
public import D37MeanLiteral
import D37MeanPin498
meta import D37MeanPin498

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin496 : Bundle := rowCandidate% make row498 498 2
def row496 := pin496.val 496
theorem edge496 : row496 M = 0 := by decide +kernel
#print axioms edge496
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
