module
public import D37MeanLiteral
import D37MeanPin312
meta import D37MeanPin312

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin310 : Bundle := rowCandidate% make row312 312 2
def row310 := pin310.val 310
theorem edge310 : row310 M = 0 := by decide +kernel
#print axioms edge310
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
