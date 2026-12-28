module
public import D37MeanLiteral
import D37MeanPin492
meta import D37MeanPin492

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin490 : Bundle := rowCandidate% make row492 492 2
def row490 := pin490.val 490
theorem edge490 : row490 M = 0 := by decide +kernel
#print axioms edge490
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
