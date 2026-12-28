module
public import D37MeanLiteral
import D37MeanPin266
meta import D37MeanPin266

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin264 : Bundle := rowCandidate% make row266 266 2
def row264 := pin264.val 264
theorem edge264 : row264 M = 0 := by decide +kernel
#print axioms edge264
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
