module
public import D37MeanLiteral
import D37MeanPin536
meta import D37MeanPin536

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin534 : Bundle := rowCandidate% make row536 536 2
def row534 := pin534.val 534
theorem edge534 : row534 M = 0 := by decide +kernel
#print axioms edge534
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
