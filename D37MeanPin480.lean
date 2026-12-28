module
public import D37MeanLiteral
import D37MeanPin482
meta import D37MeanPin482

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin480 : Bundle := rowCandidate% make row482 482 2
def row480 := pin480.val 480
theorem edge480 : row480 M = 0 := by decide +kernel
#print axioms edge480
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
