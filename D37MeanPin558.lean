module
public import D37MeanLiteral
import D37MeanPin560
meta import D37MeanPin560

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin558 : Bundle := rowCandidate% make row560 560 2
def row558 := pin558.val 558
theorem edge558 : row558 M = 0 := by decide +kernel
#print axioms edge558
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
