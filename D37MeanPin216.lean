module
public import D37MeanLiteral
import D37MeanPin218
meta import D37MeanPin218

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin216 : Bundle := rowCandidate% make row218 218 2
def row216 := pin216.val 216
theorem edge216 : row216 M = 0 := by decide +kernel
#print axioms edge216
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
