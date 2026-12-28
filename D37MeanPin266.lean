module
public import D37MeanLiteral
import D37MeanPin268
meta import D37MeanPin268

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin266 : Bundle := rowCandidate% make row268 268 2
def row266 := pin266.val 266
theorem edge266 : row266 M = 0 := by decide +kernel
#print axioms edge266
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
