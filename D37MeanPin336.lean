module
public import D37MeanLiteral
import D37MeanPin338
meta import D37MeanPin338

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin336 : Bundle := rowCandidate% make row338 338 2
def row336 := pin336.val 336
theorem edge336 : row336 M = 0 := by decide +kernel
#print axioms edge336
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
