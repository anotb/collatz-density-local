module
public import D37MeanLiteral
import D37MeanPin516
meta import D37MeanPin516

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin514 : Bundle := rowCandidate% make row516 516 2
def row514 := pin514.val 514
theorem edge514 : row514 M = 0 := by decide +kernel
#print axioms edge514
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
