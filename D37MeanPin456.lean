module
public import D37MeanLiteral
import D37MeanPin458
meta import D37MeanPin458

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin456 : Bundle := rowCandidate% make row458 458 2
def row456 := pin456.val 456
theorem edge456 : row456 M = 0 := by decide +kernel
#print axioms edge456
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
