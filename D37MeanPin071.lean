module
public import D37MeanLiteral
import D37MeanPin072
meta import D37MeanPin072

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin71 : Bundle := rowCandidate% make row72 72 1
def row71 := pin71.val 71
theorem edge71 : row71 M = 0 := by decide +kernel
#print axioms edge71
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
