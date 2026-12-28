module
public import D37MeanLiteral
import D37MeanPin508
meta import D37MeanPin508

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin506 : Bundle := rowCandidate% make row508 508 2
def row506 := pin506.val 506
theorem edge506 : row506 M = 0 := by decide +kernel
#print axioms edge506
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
