module
public import D37MeanLiteral
import D37MeanPin480
meta import D37MeanPin480

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin478 : Bundle := rowCandidate% make row480 480 2
def row478 := pin478.val 478
theorem edge478 : row478 M = 0 := by decide +kernel
#print axioms edge478
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
