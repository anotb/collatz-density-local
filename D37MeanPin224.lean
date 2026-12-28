module
public import D37MeanLiteral
import D37MeanPin226
meta import D37MeanPin226

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin224 : Bundle := rowCandidate% make row226 226 2
def row224 := pin224.val 224
theorem edge224 : row224 M = 0 := by decide +kernel
#print axioms edge224
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
