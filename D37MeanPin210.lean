module
public import D37MeanLiteral
import D37MeanPin212
meta import D37MeanPin212

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin210 : Bundle := rowCandidate% make row212 212 2
def row210 := pin210.val 210
theorem edge210 : row210 M = 0 := by decide +kernel
#print axioms edge210
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
