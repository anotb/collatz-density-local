module
public import D37MeanLiteral
import D37MeanPin074
meta import D37MeanPin074

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin73 : Bundle := rowCandidate% make row74 74 1
def row73 := pin73.val 73
theorem edge73 : row73 M = 0 := by decide +kernel
#print axioms edge73
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
