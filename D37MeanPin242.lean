module
public import D37MeanLiteral
import D37MeanPin244
meta import D37MeanPin244

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin242 : Bundle := rowCandidate% make row244 244 2
def row242 := pin242.val 242
theorem edge242 : row242 M = 0 := by decide +kernel
#print axioms edge242
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
