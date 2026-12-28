module
public import D37MeanLiteral
import D37MeanPin450
meta import D37MeanPin450

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin448 : Bundle := rowCandidate% make row450 450 2
def row448 := pin448.val 448
theorem edge448 : row448 M = 0 := by decide +kernel
#print axioms edge448
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
