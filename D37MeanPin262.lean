module
public import D37MeanLiteral
import D37MeanPin264
meta import D37MeanPin264

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin262 : Bundle := rowCandidate% make row264 264 2
def row262 := pin262.val 262
theorem edge262 : row262 M = 0 := by decide +kernel
#print axioms edge262
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
