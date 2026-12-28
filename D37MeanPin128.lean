module
public import D37MeanLiteral
import D37MeanPin129
meta import D37MeanPin129

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin128 : Bundle := rowCandidate% make row129 129 1
def row128 := pin128.val 128
theorem edge128 : row128 M = 0 := by decide +kernel
#print axioms edge128
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
