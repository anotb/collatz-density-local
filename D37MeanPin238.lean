module
public import D37MeanLiteral
import D37MeanPin240
meta import D37MeanPin240

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin238 : Bundle := rowCandidate% make row240 240 2
def row238 := pin238.val 238
theorem edge238 : row238 M = 0 := by decide +kernel
#print axioms edge238
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
