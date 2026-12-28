module
public import D37MeanLiteral
import D37MeanPin308
meta import D37MeanPin308

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin306 : Bundle := rowCandidate% make row308 308 2
def row306 := pin306.val 306
theorem edge306 : row306 M = 0 := by decide +kernel
#print axioms edge306
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
