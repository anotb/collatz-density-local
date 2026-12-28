module
public import D37MeanLiteral
import D37MeanPin478
meta import D37MeanPin478

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin476 : Bundle := rowCandidate% make row478 478 2
def row476 := pin476.val 476
theorem edge476 : row476 M = 0 := by decide +kernel
#print axioms edge476
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
