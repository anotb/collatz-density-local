module
public import D37MeanLiteral
import D37MeanPin362
meta import D37MeanPin362

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin360 : Bundle := rowCandidate% make row362 362 2
def row360 := pin360.val 360
theorem edge360 : row360 M = 0 := by decide +kernel
#print axioms edge360
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
