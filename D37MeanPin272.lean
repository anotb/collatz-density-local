module
public import D37MeanLiteral
import D37MeanPin274
meta import D37MeanPin274

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin272 : Bundle := rowCandidate% make row274 274 2
def row272 := pin272.val 272
theorem edge272 : row272 M = 0 := by decide +kernel
#print axioms edge272
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
