module
public import D37MeanLiteral
import D37MeanPin534
meta import D37MeanPin534

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin532 : Bundle := rowCandidate% make row534 534 2
def row532 := pin532.val 532
theorem edge532 : row532 M = 0 := by decide +kernel
#print axioms edge532
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
