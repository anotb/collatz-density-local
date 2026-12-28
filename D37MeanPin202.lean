module
public import D37MeanLiteral
import D37MeanPin204
meta import D37MeanPin204

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin202 : Bundle := rowCandidate% make row204 204 2
def row202 := pin202.val 202
theorem edge202 : row202 M = 0 := by decide +kernel
#print axioms edge202
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
