module
public import D37MeanLiteral
import D37MeanPin115
meta import D37MeanPin115

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin114 : Bundle := rowCandidate% make row115 115 1
def row114 := pin114.val 114
theorem edge114 : row114 M = 0 := by decide +kernel
#print axioms edge114
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
