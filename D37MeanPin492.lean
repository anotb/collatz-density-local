module
public import D37MeanLiteral
import D37MeanPin524
meta import D37MeanPin524

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin492 : Bundle := rowCandidate% make row524 524 32
def row492 := pin492.val 492
theorem edge492 : row492 M = 0 := by decide +kernel
#print axioms edge492
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
