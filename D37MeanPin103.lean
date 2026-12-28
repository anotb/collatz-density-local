module
public import D37MeanLiteral
import D37MeanPin104
meta import D37MeanPin104

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin103 : Bundle := rowCandidate% make row104 104 1
def row103 := pin103.val 103
theorem edge103 : row103 M = 0 := by decide +kernel
#print axioms edge103
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
