module
public import D37MeanLiteral
import D37MeanPin470
meta import D37MeanPin470

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin468 : Bundle := rowCandidate% make row470 470 2
def row468 := pin468.val 468
theorem edge468 : row468 M = 0 := by decide +kernel
#print axioms edge468
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
