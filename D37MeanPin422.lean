module
public import D37MeanLiteral
import D37MeanPin424
meta import D37MeanPin424

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin422 : Bundle := rowCandidate% make row424 424 2
def row422 := pin422.val 422
theorem edge422 : row422 M = 0 := by decide +kernel
#print axioms edge422
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
