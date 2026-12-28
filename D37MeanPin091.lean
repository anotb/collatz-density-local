module
public import D37MeanLiteral
import D37MeanPin107
meta import D37MeanPin107

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin91 : Bundle := rowCandidate% make row107 107 16
def row91 := pin91.val 91
theorem edge91 : row91 M = 0 := by decide +kernel
#print axioms edge91
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
