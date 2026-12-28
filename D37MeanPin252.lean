module
public import D37MeanLiteral
import D37MeanPin254
meta import D37MeanPin254

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin252 : Bundle := rowCandidate% make row254 254 2
def row252 := pin252.val 252
theorem edge252 : row252 M = 0 := by decide +kernel
#print axioms edge252
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
