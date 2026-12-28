module
public import D37MeanLiteral
import D37MeanPin360
meta import D37MeanPin360

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin358 : Bundle := rowCandidate% make row360 360 2
def row358 := pin358.val 358
theorem edge358 : row358 M = 0 := by decide +kernel
#print axioms edge358
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
