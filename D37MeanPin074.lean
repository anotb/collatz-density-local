module
public import D37MeanLiteral
import D37MeanPin075
meta import D37MeanPin075

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin74 : Bundle := rowCandidate% make row75 75 1
def row74 := pin74.val 74
theorem edge74 : row74 M = 0 := by decide +kernel
#print axioms edge74
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
