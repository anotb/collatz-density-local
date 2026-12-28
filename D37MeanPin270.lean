module
public import D37MeanLiteral
import D37MeanPin272
meta import D37MeanPin272

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin270 : Bundle := rowCandidate% make row272 272 2
def row270 := pin270.val 270
theorem edge270 : row270 M = 0 := by decide +kernel
#print axioms edge270
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
