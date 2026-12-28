module
public import D37MeanLiteral
import D37MeanPin276
meta import D37MeanPin276

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin274 : Bundle := rowCandidate% make row276 276 2
def row274 := pin274.val 274
theorem edge274 : row274 M = 0 := by decide +kernel
#print axioms edge274
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
