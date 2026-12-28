module
public import D37MeanLiteral
import D37MeanPin122
meta import D37MeanPin122

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin121 : Bundle := rowCandidate% make row122 122 1
def row121 := pin121.val 121
theorem edge121 : row121 M = 0 := by decide +kernel
#print axioms edge121
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
