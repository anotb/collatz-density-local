module
public import D37MeanLiteral
import D37MeanPin376
meta import D37MeanPin376

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin374 : Bundle := rowCandidate% make row376 376 2
def row374 := pin374.val 374
theorem edge374 : row374 M = 0 := by decide +kernel
#print axioms edge374
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
