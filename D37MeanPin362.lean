module
public import D37MeanLiteral
import D37MeanPin364
meta import D37MeanPin364

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin362 : Bundle := rowCandidate% make row364 364 2
def row362 := pin362.val 362
theorem edge362 : row362 M = 0 := by decide +kernel
#print axioms edge362
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
