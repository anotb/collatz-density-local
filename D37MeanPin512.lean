module
public import D37MeanLiteral
import D37MeanPin514
meta import D37MeanPin514

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin512 : Bundle := rowCandidate% make row514 514 2
def row512 := pin512.val 512
theorem edge512 : row512 M = 0 := by decide +kernel
#print axioms edge512
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
