module
public import D37MeanLiteral
import D37MeanPin520
meta import D37MeanPin520

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin518 : Bundle := rowCandidate% make row520 520 2
def row518 := pin518.val 518
theorem edge518 : row518 M = 0 := by decide +kernel
#print axioms edge518
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
