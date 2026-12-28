module
public import D37MeanLiteral
import D37MeanPin133
meta import D37MeanPin133

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin132 : Bundle := rowCandidate% make row133 133 1
def row132 := pin132.val 132
theorem edge132 : row132 M = 0 := by decide +kernel
#print axioms edge132
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
