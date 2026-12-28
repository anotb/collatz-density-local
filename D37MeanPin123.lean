module
public import D37MeanLiteral
import D37MeanPin140
meta import D37MeanPin140

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin123 : Bundle := rowCandidate% make row140 140 17
def row123 := pin123.val 123
theorem edge123 : row123 M = 0 := by decide +kernel
#print axioms edge123
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
