module
public import D37MeanLiteral
import D37MeanPin162
meta import D37MeanPin162

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin160 : Bundle := rowCandidate% make row162 162 2
def row160 := pin160.val 160
theorem edge160 : row160 M = 0 := by decide +kernel
#print axioms edge160
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
