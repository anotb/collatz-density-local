module
public import D37MeanLiteral
import D37MeanPin518
meta import D37MeanPin518

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin516 : Bundle := rowCandidate% make row518 518 2
def row516 := pin516.val 516
theorem edge516 : row516 M = 0 := by decide +kernel
#print axioms edge516
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
