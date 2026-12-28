module
public import D37MeanLiteral
import D37MeanPin250
meta import D37MeanPin250

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin248 : Bundle := rowCandidate% make row250 250 2
def row248 := pin248.val 248
theorem edge248 : row248 M = 0 := by decide +kernel
#print axioms edge248
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
