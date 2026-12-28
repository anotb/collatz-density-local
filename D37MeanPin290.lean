module
public import D37MeanLiteral
import D37MeanPin292
meta import D37MeanPin292

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin290 : Bundle := rowCandidate% make row292 292 2
def row290 := pin290.val 290
theorem edge290 : row290 M = 0 := by decide +kernel
#print axioms edge290
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
