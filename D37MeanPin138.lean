module
public import D37MeanLiteral
import D37MeanPin140
meta import D37MeanPin140

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin138 : Bundle := rowCandidate% make row140 140 2
def row138 := pin138.val 138
theorem edge138 : row138 M = 0 := by decide +kernel
#print axioms edge138
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
