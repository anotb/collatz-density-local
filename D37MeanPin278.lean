module
public import D37MeanLiteral
import D37MeanPin280
meta import D37MeanPin280

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin278 : Bundle := rowCandidate% make row280 280 2
def row278 := pin278.val 278
theorem edge278 : row278 M = 0 := by decide +kernel
#print axioms edge278
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
