module
public import D37MeanLiteral
import D37MeanPin510
meta import D37MeanPin510

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin508 : Bundle := rowCandidate% make row510 510 2
def row508 := pin508.val 508
theorem edge508 : row508 M = 0 := by decide +kernel
#print axioms edge508
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
