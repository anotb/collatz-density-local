module
public import D37MeanLiteral
import D37MeanPin126
meta import D37MeanPin126

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin125 : Bundle := rowCandidate% make row126 126 1
def row125 := pin125.val 125
theorem edge125 : row125 M = 0 := by decide +kernel
#print axioms edge125
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
