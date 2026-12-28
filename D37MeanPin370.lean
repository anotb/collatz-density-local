module
public import D37MeanLiteral
import D37MeanPin372
meta import D37MeanPin372

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin370 : Bundle := rowCandidate% make row372 372 2
def row370 := pin370.val 370
theorem edge370 : row370 M = 0 := by decide +kernel
#print axioms edge370
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
