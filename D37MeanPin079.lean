module
public import D37MeanLiteral
import D37MeanPin080
meta import D37MeanPin080

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin79 : Bundle := rowCandidate% make row80 80 1
def row79 := pin79.val 79
theorem edge79 : row79 M = 0 := by decide +kernel
#print axioms edge79
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
