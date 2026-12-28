module
public import D37MeanLiteral
import D37MeanPin380
meta import D37MeanPin380

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin378 : Bundle := rowCandidate% make row380 380 2
def row378 := pin378.val 378
theorem edge378 : row378 M = 0 := by decide +kernel
#print axioms edge378
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
