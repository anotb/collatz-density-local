module
public import D37MeanLiteral
import D37MeanPin446
meta import D37MeanPin446

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin444 : Bundle := rowCandidate% make row446 446 2
def row444 := pin444.val 444
theorem edge444 : row444 M = 0 := by decide +kernel
#print axioms edge444
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
