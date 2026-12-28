module
public import D37MeanLiteral
import D37MeanPin180
meta import D37MeanPin180

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin178 : Bundle := rowCandidate% make row180 180 2
def row178 := pin178.val 178
theorem edge178 : row178 M = 0 := by decide +kernel
#print axioms edge178
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
