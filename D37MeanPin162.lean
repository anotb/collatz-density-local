module
public import D37MeanLiteral
import D37MeanPin164
meta import D37MeanPin164

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin162 : Bundle := rowCandidate% make row164 164 2
def row162 := pin162.val 162
theorem edge162 : row162 M = 0 := by decide +kernel
#print axioms edge162
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
