module
public import D37MeanLiteral
import D37MeanPin454
meta import D37MeanPin454

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin452 : Bundle := rowCandidate% make row454 454 2
def row452 := pin452.val 452
theorem edge452 : row452 M = 0 := by decide +kernel
#print axioms edge452
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
