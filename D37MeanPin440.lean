module
public import D37MeanLiteral
import D37MeanPin442
meta import D37MeanPin442

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin440 : Bundle := rowCandidate% make row442 442 2
def row440 := pin440.val 440
theorem edge440 : row440 M = 0 := by decide +kernel
#print axioms edge440
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
