module
public import D37MeanLiteral
import D37MeanPin278
meta import D37MeanPin278

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin276 : Bundle := rowCandidate% make row278 278 2
def row276 := pin276.val 276
theorem edge276 : row276 M = 0 := by decide +kernel
#print axioms edge276
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
