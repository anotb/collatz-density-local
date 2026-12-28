module
public import D37MeanLiteral
import D37MeanPin071
meta import D37MeanPin071

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin70 : Bundle := rowCandidate% make row71 71 1
def row70 := pin70.val 70
theorem edge70 : row70 M = 0 := by decide +kernel
#print axioms edge70
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
