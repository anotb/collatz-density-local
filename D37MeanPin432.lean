module
public import D37MeanLiteral
import D37MeanPin434
meta import D37MeanPin434

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin432 : Bundle := rowCandidate% make row434 434 2
def row432 := pin432.val 432
theorem edge432 : row432 M = 0 := by decide +kernel
#print axioms edge432
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
