module
public import D37MeanLiteral
import D37MeanPin582
meta import D37MeanPin582

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin580 : Bundle := rowCandidate% make row582 582 2
def row580 := pin580.val 580
theorem edge580 : row580 M = 0 := by decide +kernel
#print axioms edge580
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
