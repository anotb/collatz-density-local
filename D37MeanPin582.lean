module
public import D37MeanLiteral
import D37MeanPin584
meta import D37MeanPin584

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin582 : Bundle := rowCandidate% make row584 584 2
def row582 := pin582.val 582
theorem edge582 : row582 M = 0 := by decide +kernel
#print axioms edge582
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
