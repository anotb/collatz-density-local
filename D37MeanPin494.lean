module
public import D37MeanLiteral
import D37MeanPin496
meta import D37MeanPin496

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin494 : Bundle := rowCandidate% make row496 496 2
def row494 := pin494.val 494
theorem edge494 : row494 M = 0 := by decide +kernel
#print axioms edge494
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
