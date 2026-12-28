module
public import D37MeanLiteral
import D37MeanPin436
meta import D37MeanPin436

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin434 : Bundle := rowCandidate% make row436 436 2
def row434 := pin434.val 434
theorem edge434 : row434 M = 0 := by decide +kernel
#print axioms edge434
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
