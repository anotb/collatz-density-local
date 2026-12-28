module
public import D37MeanLiteral
import D37MeanPin236
meta import D37MeanPin236

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin234 : Bundle := rowCandidate% make row236 236 2
def row234 := pin234.val 234
theorem edge234 : row234 M = 0 := by decide +kernel
#print axioms edge234
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
