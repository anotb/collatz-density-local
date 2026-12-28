module
public import D37MeanLiteral
import D37MeanPin378
meta import D37MeanPin378

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin376 : Bundle := rowCandidate% make row378 378 2
def row376 := pin376.val 376
theorem edge376 : row376 M = 0 := by decide +kernel
#print axioms edge376
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
