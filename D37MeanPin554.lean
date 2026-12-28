module
public import D37MeanLiteral
import D37MeanPin556
meta import D37MeanPin556

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin554 : Bundle := rowCandidate% make row556 556 2
def row554 := pin554.val 554
theorem edge554 : row554 M = 0 := by decide +kernel
#print axioms edge554
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
