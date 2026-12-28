module
public import D37MeanLiteral
import D37MeanPin282
meta import D37MeanPin282

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin280 : Bundle := rowCandidate% make row282 282 2
def row280 := pin280.val 280
theorem edge280 : row280 M = 0 := by decide +kernel
#print axioms edge280
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
