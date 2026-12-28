module
public import D37MeanLiteral
import D37MeanPin073
meta import D37MeanPin073

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin72 : Bundle := rowCandidate% make row73 73 1
def row72 := pin72.val 72
theorem edge72 : row72 M = 0 := by decide +kernel
#print axioms edge72
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
