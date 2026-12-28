module
public import D37MeanLiteral
import D37MeanPin262
meta import D37MeanPin262

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin260 : Bundle := rowCandidate% make row262 262 2
def row260 := pin260.val 260
theorem edge260 : row260 M = 0 := by decide +kernel
#print axioms edge260
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
