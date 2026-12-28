module
public import D37MeanLiteral
import D37MeanPin540
meta import D37MeanPin540

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin538 : Bundle := rowCandidate% make row540 540 2
def row538 := pin538.val 538
theorem edge538 : row538 M = 0 := by decide +kernel
#print axioms edge538
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
