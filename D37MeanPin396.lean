module
public import D37MeanLiteral
import D37MeanPin460
meta import D37MeanPin460

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin396 : Bundle := rowCandidate% make row460 460 64
def row396 := pin396.val 396
theorem edge396 : row396 M = 0 := by decide +kernel
#print axioms edge396
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
