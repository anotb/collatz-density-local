module
public import D37MeanLiteral
import D37MeanPin196
meta import D37MeanPin196

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin194 : Bundle := rowCandidate% make row196 196 2
def row194 := pin194.val 194
theorem edge194 : row194 M = 0 := by decide +kernel
#print axioms edge194
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
