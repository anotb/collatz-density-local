module
public import D37MeanLiteral
import D37MeanPin332
meta import D37MeanPin332

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin300 : Bundle := rowCandidate% make row332 332 32
def row300 := pin300.val 300
theorem edge300 : row300 M = 0 := by decide +kernel
#print axioms edge300
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
