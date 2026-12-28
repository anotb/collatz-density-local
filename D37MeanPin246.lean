module
public import D37MeanLiteral
import D37MeanPin248
meta import D37MeanPin248

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin246 : Bundle := rowCandidate% make row248 248 2
def row246 := pin246.val 246
theorem edge246 : row246 M = 0 := by decide +kernel
#print axioms edge246
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
