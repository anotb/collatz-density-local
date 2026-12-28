module
public import D37MeanLiteral
import D37MeanPin500
meta import D37MeanPin500

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin498 : Bundle := rowCandidate% make row500 500 2
def row498 := pin498.val 498
theorem edge498 : row498 M = 0 := by decide +kernel
#print axioms edge498
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
