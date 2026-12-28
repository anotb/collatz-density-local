module
public import D37MeanLiteral
import D37MeanPin121
meta import D37MeanPin121

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin120 : Bundle := rowCandidate% make row121 121 1
def row120 := pin120.val 120
theorem edge120 : row120 M = 0 := by decide +kernel
#print axioms edge120
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
