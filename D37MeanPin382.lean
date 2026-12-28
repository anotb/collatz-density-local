module
public import D37MeanLiteral
import D37MeanPin384
meta import D37MeanPin384

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin382 : Bundle := rowCandidate% make row384 384 2
def row382 := pin382.val 382
theorem edge382 : row382 M = 0 := by decide +kernel
#print axioms edge382
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
