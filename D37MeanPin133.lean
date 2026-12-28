module
public import D37MeanLiteral
import D37MeanPin134
meta import D37MeanPin134

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin133 : Bundle := rowCandidate% make row134 134 1
def row133 := pin133.val 133
theorem edge133 : row133 M = 0 := by decide +kernel
#print axioms edge133
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
