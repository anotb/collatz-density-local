module
public import D37MeanLiteral
import D37MeanPin572
meta import D37MeanPin572

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin570 : Bundle := rowCandidate% make row572 572 2
def row570 := pin570.val 570
theorem edge570 : row570 M = 0 := by decide +kernel
#print axioms edge570
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
