module
public import D37MeanLiteral
import D37MeanPin286
meta import D37MeanPin286

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin284 : Bundle := rowCandidate% make row286 286 2
def row284 := pin284.val 284
theorem edge284 : row284 M = 0 := by decide +kernel
#print axioms edge284
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
