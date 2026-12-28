module
public import D37MeanLiteral
import D37MeanPin476
meta import D37MeanPin476

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin474 : Bundle := rowCandidate% make row476 476 2
def row474 := pin474.val 474
theorem edge474 : row474 M = 0 := by decide +kernel
#print axioms edge474
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
