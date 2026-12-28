module
public import D37MeanLiteral
import D37MeanPin068
meta import D37MeanPin068

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin67 : Bundle := rowCandidate% make row68 68 1
def row67 := pin67.val 67
theorem edge67 : row67 M = 0 := by decide +kernel
#print axioms edge67
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
