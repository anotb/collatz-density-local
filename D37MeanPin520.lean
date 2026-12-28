module
public import D37MeanLiteral
import D37MeanPin522
meta import D37MeanPin522

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin520 : Bundle := rowCandidate% make row522 522 2
def row520 := pin520.val 520
theorem edge520 : row520 M = 0 := by decide +kernel
#print axioms edge520
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
