module
public import D37MeanLiteral
import D37MeanPin484
meta import D37MeanPin484

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin482 : Bundle := rowCandidate% make row484 484 2
def row482 := pin482.val 482
theorem edge482 : row482 M = 0 := by decide +kernel
#print axioms edge482
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
