module
public import D37MeanLiteral
import D37MeanPin204
meta import D37MeanPin204

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin172 : Bundle := rowCandidate% make row204 204 32
def row172 := pin172.val 172
theorem edge172 : row172 M = 0 := by decide +kernel
#print axioms edge172
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
