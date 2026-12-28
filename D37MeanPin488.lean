module
public import D37MeanLiteral
import D37MeanPin490
meta import D37MeanPin490

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin488 : Bundle := rowCandidate% make row490 490 2
def row488 := pin488.val 488
theorem edge488 : row488 M = 0 := by decide +kernel
#print axioms edge488
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
