module
public import D37MeanLiteral
import D37MeanPin198
meta import D37MeanPin198

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin196 : Bundle := rowCandidate% make row198 198 2
def row196 := pin196.val 196
theorem edge196 : row196 M = 0 := by decide +kernel
#print axioms edge196
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
