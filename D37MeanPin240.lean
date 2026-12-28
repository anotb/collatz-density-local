module
public import D37MeanLiteral
import D37MeanPin242
meta import D37MeanPin242

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin240 : Bundle := rowCandidate% make row242 242 2
def row240 := pin240.val 240
theorem edge240 : row240 M = 0 := by decide +kernel
#print axioms edge240
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
