module
public import D37MeanLiteral
import D37MeanPin284
meta import D37MeanPin284

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin282 : Bundle := rowCandidate% make row284 284 2
def row282 := pin282.val 282
theorem edge282 : row282 M = 0 := by decide +kernel
#print axioms edge282
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
