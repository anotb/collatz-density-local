module
public import D37MeanLiteral
import D37MeanPin131
meta import D37MeanPin131

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin130 : Bundle := rowCandidate% make row131 131 1
def row130 := pin130.val 130
theorem edge130 : row130 M = 0 := by decide +kernel
#print axioms edge130
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
