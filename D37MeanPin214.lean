module
public import D37MeanLiteral
import D37MeanPin216
meta import D37MeanPin216

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin214 : Bundle := rowCandidate% make row216 216 2
def row214 := pin214.val 214
theorem edge214 : row214 M = 0 := by decide +kernel
#print axioms edge214
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
