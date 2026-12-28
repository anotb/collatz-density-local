module
public import D37MeanLiteral
import D37MeanPin224
meta import D37MeanPin224

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin222 : Bundle := rowCandidate% make row224 224 2
def row222 := pin222.val 222
theorem edge222 : row222 M = 0 := by decide +kernel
#print axioms edge222
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
