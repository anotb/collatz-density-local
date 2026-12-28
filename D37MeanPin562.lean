module
public import D37MeanLiteral
import D37MeanPin564
meta import D37MeanPin564

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin562 : Bundle := rowCandidate% make row564 564 2
def row562 := pin562.val 562
theorem edge562 : row562 M = 0 := by decide +kernel
#print axioms edge562
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
