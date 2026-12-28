module
public import D37MeanLiteral
import D37MeanPin570
meta import D37MeanPin570

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin568 : Bundle := rowCandidate% make row570 570 2
def row568 := pin568.val 568
theorem edge568 : row568 M = 0 := by decide +kernel
#print axioms edge568
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
