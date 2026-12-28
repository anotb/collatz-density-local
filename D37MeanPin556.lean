module
public import D37MeanLiteral
import D37MeanPin558
meta import D37MeanPin558

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin556 : Bundle := rowCandidate% make row558 558 2
def row556 := pin556.val 556
theorem edge556 : row556 M = 0 := by decide +kernel
#print axioms edge556
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
