module
public import D37MeanLiteral
import D37MeanPin158
meta import D37MeanPin158

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin156 : Bundle := rowCandidate% make row158 158 2
def row156 := pin156.val 156
theorem edge156 : row156 M = 0 := by decide +kernel
#print axioms edge156
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
