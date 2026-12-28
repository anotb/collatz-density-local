module
public import D37MeanLiteral
import D37MeanPin336
meta import D37MeanPin336

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin334 : Bundle := rowCandidate% make row336 336 2
def row334 := pin334.val 334
theorem edge334 : row334 M = 0 := by decide +kernel
#print axioms edge334
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
