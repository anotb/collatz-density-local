module
public import D37MeanLiteral
import D37MeanPin554
meta import D37MeanPin554

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin552 : Bundle := rowCandidate% make row554 554 2
def row552 := pin552.val 552
theorem edge552 : row552 M = 0 := by decide +kernel
#print axioms edge552
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
