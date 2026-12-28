module
public import D37MeanLiteral
import D37MeanPin530
meta import D37MeanPin530

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin528 : Bundle := rowCandidate% make row530 530 2
def row528 := pin528.val 528
theorem edge528 : row528 M = 0 := by decide +kernel
#print axioms edge528
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
