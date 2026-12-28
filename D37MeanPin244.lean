module
public import D37MeanLiteral
import D37MeanPin246
meta import D37MeanPin246

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin244 : Bundle := rowCandidate% make row246 246 2
def row244 := pin244.val 244
theorem edge244 : row244 M = 0 := by decide +kernel
#print axioms edge244
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
