module
public import D37MeanLiteral
import D37MeanPin232
meta import D37MeanPin232

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin230 : Bundle := rowCandidate% make row232 232 2
def row230 := pin230.val 230
theorem edge230 : row230 M = 0 := by decide +kernel
#print axioms edge230
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
