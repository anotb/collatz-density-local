module
public import D37MeanLiteral
import D37MeanPin474
meta import D37MeanPin474

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin472 : Bundle := rowCandidate% make row474 474 2
def row472 := pin472.val 472
theorem edge472 : row472 M = 0 := by decide +kernel
#print axioms edge472
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
