module
public import D37MeanLiteral
import D37MeanPin568
meta import D37MeanPin568

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin566 : Bundle := rowCandidate% make row568 568 2
def row566 := pin566.val 566
theorem edge566 : row566 M = 0 := by decide +kernel
#print axioms edge566
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
