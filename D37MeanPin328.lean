module
public import D37MeanLiteral
import D37MeanPin330
meta import D37MeanPin330

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin328 : Bundle := rowCandidate% make row330 330 2
def row328 := pin328.val 328
theorem edge328 : row328 M = 0 := by decide +kernel
#print axioms edge328
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
