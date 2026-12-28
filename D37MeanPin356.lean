module
public import D37MeanLiteral
import D37MeanPin358
meta import D37MeanPin358

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin356 : Bundle := rowCandidate% make row358 358 2
def row356 := pin356.val 356
theorem edge356 : row356 M = 0 := by decide +kernel
#print axioms edge356
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
