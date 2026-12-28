module
public import D37MeanLiteral
import D37MeanPin288
meta import D37MeanPin288

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin286 : Bundle := rowCandidate% make row288 288 2
def row286 := pin286.val 286
theorem edge286 : row286 M = 0 := by decide +kernel
#print axioms edge286
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
