module
public import D37MeanLiteral
import D37MeanPin296
meta import D37MeanPin296

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin294 : Bundle := rowCandidate% make row296 296 2
def row294 := pin294.val 294
theorem edge294 : row294 M = 0 := by decide +kernel
#print axioms edge294
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
