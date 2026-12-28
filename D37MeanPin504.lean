module
public import D37MeanLiteral
import D37MeanPin506
meta import D37MeanPin506

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin504 : Bundle := rowCandidate% make row506 506 2
def row504 := pin504.val 504
theorem edge504 : row504 M = 0 := by decide +kernel
#print axioms edge504
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
