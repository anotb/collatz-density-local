module
public import D37MeanLiteral
import D37MeanPin444
meta import D37MeanPin444

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin442 : Bundle := rowCandidate% make row444 444 2
def row442 := pin442.val 442
theorem edge442 : row442 M = 0 := by decide +kernel
#print axioms edge442
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
