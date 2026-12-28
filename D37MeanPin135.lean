module
public import D37MeanLiteral
import D37MeanPin136
meta import D37MeanPin136

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin135 : Bundle := rowCandidate% make row136 136 1
def row135 := pin135.val 135
theorem edge135 : row135 M = 0 := by decide +kernel
#print axioms edge135
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
