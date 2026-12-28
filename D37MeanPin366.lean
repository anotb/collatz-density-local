module
public import D37MeanLiteral
import D37MeanPin368
meta import D37MeanPin368

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin366 : Bundle := rowCandidate% make row368 368 2
def row366 := pin366.val 366
theorem edge366 : row366 M = 0 := by decide +kernel
#print axioms edge366
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
