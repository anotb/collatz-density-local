module
public import D37MeanLiteral
import D37MeanPin290
meta import D37MeanPin290

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin288 : Bundle := rowCandidate% make row290 290 2
def row288 := pin288.val 288
theorem edge288 : row288 M = 0 := by decide +kernel
#print axioms edge288
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
