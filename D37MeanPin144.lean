module
public import D37MeanLiteral
import D37MeanPin146
meta import D37MeanPin146

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin144 : Bundle := rowCandidate% make row146 146 2
def row144 := pin144.val 144
theorem edge144 : row144 M = 0 := by decide +kernel
#print axioms edge144
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
