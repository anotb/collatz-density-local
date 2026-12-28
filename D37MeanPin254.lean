module
public import D37MeanLiteral
import D37MeanPin256
meta import D37MeanPin256

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin254 : Bundle := rowCandidate% make row256 256 2
def row254 := pin254.val 254
theorem edge254 : row254 M = 0 := by decide +kernel
#print axioms edge254
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
