module
public import D37MeanLiteral
import D37MeanPin460
meta import D37MeanPin460

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin428 : Bundle := rowCandidate% make row460 460 32
def row428 := pin428.val 428
theorem edge428 : row428 M = 0 := by decide +kernel
#print axioms edge428
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
