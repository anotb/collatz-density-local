module
public import D37MeanLiteral
import D37MeanPin144
meta import D37MeanPin144

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin142 : Bundle := rowCandidate% make row144 144 2
def row142 := pin142.val 142
theorem edge142 : row142 M = 0 := by decide +kernel
#print axioms edge142
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
