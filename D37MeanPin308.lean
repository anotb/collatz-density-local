module
public import D37MeanLiteral
import D37MeanPin310
meta import D37MeanPin310

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin308 : Bundle := rowCandidate% make row310 310 2
def row308 := pin308.val 308
theorem edge308 : row308 M = 0 := by decide +kernel
#print axioms edge308
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
