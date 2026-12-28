module
public import D37MeanLiteral
import D37MeanPin332
meta import D37MeanPin332

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin330 : Bundle := rowCandidate% make row332 332 2
def row330 := pin330.val 330
theorem edge330 : row330 M = 0 := by decide +kernel
#print axioms edge330
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
