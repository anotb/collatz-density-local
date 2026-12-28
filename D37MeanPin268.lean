module
public import D37MeanLiteral
import D37MeanPin332
meta import D37MeanPin332

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin268 : Bundle := rowCandidate% make row332 332 64
def row268 := pin268.val 268
theorem edge268 : row268 M = 0 := by decide +kernel
#print axioms edge268
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
