module
public import D37MeanLiteral
import D37MeanPin438
meta import D37MeanPin438

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin436 : Bundle := rowCandidate% make row438 438 2
def row436 := pin436.val 436
theorem edge436 : row436 M = 0 := by decide +kernel
#print axioms edge436
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
