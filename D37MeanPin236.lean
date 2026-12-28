module
public import D37MeanLiteral
import D37MeanPin268
meta import D37MeanPin268

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin236 : Bundle := rowCandidate% make row268 268 32
def row236 := pin236.val 236
theorem edge236 : row236 M = 0 := by decide +kernel
#print axioms edge236
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
