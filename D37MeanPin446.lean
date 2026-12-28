module
public import D37MeanLiteral
import D37MeanPin448
meta import D37MeanPin448

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin446 : Bundle := rowCandidate% make row448 448 2
def row446 := pin446.val 446
theorem edge446 : row446 M = 0 := by decide +kernel
#print axioms edge446
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
