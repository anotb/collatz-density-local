module
public import D37MeanLiteral
import D37MeanPin156
meta import D37MeanPin156

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin154 : Bundle := rowCandidate% make row156 156 2
def row154 := pin154.val 154
theorem edge154 : row154 M = 0 := by decide +kernel
#print axioms edge154
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
