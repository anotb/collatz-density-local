module
public import D37MeanLiteral
import D37MeanPin340
meta import D37MeanPin340

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin338 : Bundle := rowCandidate% make row340 340 2
def row338 := pin338.val 338
theorem edge338 : row338 M = 0 := by decide +kernel
#print axioms edge338
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
