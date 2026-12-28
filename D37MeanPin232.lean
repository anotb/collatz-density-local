module
public import D37MeanLiteral
import D37MeanPin234
meta import D37MeanPin234

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin232 : Bundle := rowCandidate% make row234 234 2
def row232 := pin232.val 232
theorem edge232 : row232 M = 0 := by decide +kernel
#print axioms edge232
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
