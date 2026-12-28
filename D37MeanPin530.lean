module
public import D37MeanLiteral
import D37MeanPin532
meta import D37MeanPin532

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin530 : Bundle := rowCandidate% make row532 532 2
def row530 := pin530.val 530
theorem edge530 : row530 M = 0 := by decide +kernel
#print axioms edge530
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
