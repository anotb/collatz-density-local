module
public import D37MeanLiteral
import D37MeanPin426
meta import D37MeanPin426

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin424 : Bundle := rowCandidate% make row426 426 2
def row424 := pin424.val 424
theorem edge424 : row424 M = 0 := by decide +kernel
#print axioms edge424
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
