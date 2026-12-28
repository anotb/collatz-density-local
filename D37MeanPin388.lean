module
public import D37MeanLiteral
import D37MeanPin390
meta import D37MeanPin390

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin388 : Bundle := rowCandidate% make row390 390 2
def row388 := pin388.val 388
theorem edge388 : row388 M = 0 := by decide +kernel
#print axioms edge388
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
