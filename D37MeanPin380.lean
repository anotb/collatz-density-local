module
public import D37MeanLiteral
import D37MeanPin382
meta import D37MeanPin382

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin380 : Bundle := rowCandidate% make row382 382 2
def row380 := pin380.val 380
theorem edge380 : row380 M = 0 := by decide +kernel
#print axioms edge380
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
