module
public import D37MeanLiteral
import D37MeanPin488
meta import D37MeanPin488

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin486 : Bundle := rowCandidate% make row488 488 2
def row486 := pin486.val 486
theorem edge486 : row486 M = 0 := by decide +kernel
#print axioms edge486
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
