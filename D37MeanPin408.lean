module
public import D37MeanLiteral
import D37MeanPin410
meta import D37MeanPin410

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin408 : Bundle := rowCandidate% make row410 410 2
def row408 := pin408.val 408
theorem edge408 : row408 M = 0 := by decide +kernel
#print axioms edge408
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
