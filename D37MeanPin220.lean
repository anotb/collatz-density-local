module
public import D37MeanLiteral
import D37MeanPin222
meta import D37MeanPin222

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin220 : Bundle := rowCandidate% make row222 222 2
def row220 := pin220.val 220
theorem edge220 : row220 M = 0 := by decide +kernel
#print axioms edge220
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
