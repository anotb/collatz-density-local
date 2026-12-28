module
public import D37MeanLiteral
import D37MeanPin214
meta import D37MeanPin214

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin212 : Bundle := rowCandidate% make row214 214 2
def row212 := pin212.val 212
theorem edge212 : row212 M = 0 := by decide +kernel
#print axioms edge212
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
