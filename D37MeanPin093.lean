module
public import D37MeanLiteral
import D37MeanPin094
meta import D37MeanPin094

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin93 : Bundle := rowCandidate% make row94 94 1
def row93 := pin93.val 93
theorem edge93 : row93 M = 0 := by decide +kernel
#print axioms edge93
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
