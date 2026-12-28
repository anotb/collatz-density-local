module
public import D37MeanLiteral
import D37MeanPin562
meta import D37MeanPin562

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin560 : Bundle := rowCandidate% make row562 562 2
def row560 := pin560.val 560
theorem edge560 : row560 M = 0 := by decide +kernel
#print axioms edge560
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
