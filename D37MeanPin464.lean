module
public import D37MeanLiteral
import D37MeanPin466
meta import D37MeanPin466

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin464 : Bundle := rowCandidate% make row466 466 2
def row464 := pin464.val 464
theorem edge464 : row464 M = 0 := by decide +kernel
#print axioms edge464
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
