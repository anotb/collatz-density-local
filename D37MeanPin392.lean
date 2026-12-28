module
public import D37MeanLiteral
import D37MeanPin394
meta import D37MeanPin394

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin392 : Bundle := rowCandidate% make row394 394 2
def row392 := pin392.val 392
theorem edge392 : row392 M = 0 := by decide +kernel
#print axioms edge392
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
