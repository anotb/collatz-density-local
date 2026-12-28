module
public import D37MeanLiteral
import D37MeanPin101
meta import D37MeanPin101

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin100 : Bundle := rowCandidate% make row101 101 1
def row100 := pin100.val 100
theorem edge100 : row100 M = 0 := by decide +kernel
#print axioms edge100
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
