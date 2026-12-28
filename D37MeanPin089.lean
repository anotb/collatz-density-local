module
public import D37MeanLiteral
import D37MeanPin090
meta import D37MeanPin090

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin89 : Bundle := rowCandidate% make row90 90 1
def row89 := pin89.val 89
theorem edge89 : row89 M = 0 := by decide +kernel
#print axioms edge89
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
