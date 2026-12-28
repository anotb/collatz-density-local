module
public import D37MeanLiteral
import D37MeanPin396
meta import D37MeanPin396

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin394 : Bundle := rowCandidate% make row396 396 2
def row394 := pin394.val 394
theorem edge394 : row394 M = 0 := by decide +kernel
#print axioms edge394
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
