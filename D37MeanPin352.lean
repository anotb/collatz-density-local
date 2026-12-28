module
public import D37MeanLiteral
import D37MeanPin354
meta import D37MeanPin354

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin352 : Bundle := rowCandidate% make row354 354 2
def row352 := pin352.val 352
theorem edge352 : row352 M = 0 := by decide +kernel
#print axioms edge352
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
