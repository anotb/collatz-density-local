module
public import D37MeanLiteral
import D37MeanPin258
meta import D37MeanPin258

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin256 : Bundle := rowCandidate% make row258 258 2
def row256 := pin256.val 256
theorem edge256 : row256 M = 0 := by decide +kernel
#print axioms edge256
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
