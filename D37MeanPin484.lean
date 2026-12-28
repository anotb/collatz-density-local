module
public import D37MeanLiteral
import D37MeanPin486
meta import D37MeanPin486

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin484 : Bundle := rowCandidate% make row486 486 2
def row484 := pin484.val 484
theorem edge484 : row484 M = 0 := by decide +kernel
#print axioms edge484
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
