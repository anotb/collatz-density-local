module
public import D37MeanLiteral
import D37MeanPin370
meta import D37MeanPin370

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin368 : Bundle := rowCandidate% make row370 370 2
def row368 := pin368.val 368
theorem edge368 : row368 M = 0 := by decide +kernel
#print axioms edge368
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
