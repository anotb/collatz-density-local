module
public import D37MeanLiteral
import D37MeanPin117
meta import D37MeanPin117

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin116 : Bundle := rowCandidate% make row117 117 1
def row116 := pin116.val 116
theorem edge116 : row116 M = 0 := by decide +kernel
#print axioms edge116
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
