module
public import D37MeanLiteral
import D37MeanPin396
meta import D37MeanPin396

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin364 : Bundle := rowCandidate% make row396 396 32
def row364 := pin364.val 364
theorem edge364 : row364 M = 0 := by decide +kernel
#print axioms edge364
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
