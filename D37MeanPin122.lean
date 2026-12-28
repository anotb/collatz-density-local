module
public import D37MeanLiteral
import D37MeanPin123
meta import D37MeanPin123

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin122 : Bundle := rowCandidate% make row123 123 1
def row122 := pin122.val 122
theorem edge122 : row122 M = 0 := by decide +kernel
#print axioms edge122
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
