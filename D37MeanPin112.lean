module
public import D37MeanLiteral
import D37MeanPin113
meta import D37MeanPin113

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin112 : Bundle := rowCandidate% make row113 113 1
def row112 := pin112.val 112
theorem edge112 : row112 M = 0 := by decide +kernel
#print axioms edge112
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
