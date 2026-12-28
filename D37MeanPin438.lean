module
public import D37MeanLiteral
import D37MeanPin440
meta import D37MeanPin440

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin438 : Bundle := rowCandidate% make row440 440 2
def row438 := pin438.val 438
theorem edge438 : row438 M = 0 := by decide +kernel
#print axioms edge438
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
