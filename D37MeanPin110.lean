module
public import D37MeanLiteral
import D37MeanPin111
meta import D37MeanPin111

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin110 : Bundle := rowCandidate% make row111 111 1
def row110 := pin110.val 110
theorem edge110 : row110 M = 0 := by decide +kernel
#print axioms edge110
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
