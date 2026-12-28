module
public import D37MeanLiteral
import D37MeanPin204
meta import D37MeanPin204

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin140 : Bundle := rowCandidate% make row204 204 64
def row140 := pin140.val 140
theorem edge140 : row140 M = 0 := by decide +kernel
#print axioms edge140
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
