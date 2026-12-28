module
public import D37MeanLiteral
import D37MeanPin132
meta import D37MeanPin132

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin131 : Bundle := rowCandidate% make row132 132 1
def row131 := pin131.val 131
theorem edge131 : row131 M = 0 := by decide +kernel
#print axioms edge131
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
