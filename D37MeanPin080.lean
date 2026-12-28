module
public import D37MeanLiteral
import D37MeanPin081
meta import D37MeanPin081

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin80 : Bundle := rowCandidate% make row81 81 1
def row80 := pin80.val 80
theorem edge80 : row80 M = 0 := by decide +kernel
#print axioms edge80
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
