module
public import D37MeanLiteral
import D37MeanPin460
meta import D37MeanPin460

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin458 : Bundle := rowCandidate% make row460 460 2
def row458 := pin458.val 458
theorem edge458 : row458 M = 0 := by decide +kernel
#print axioms edge458
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
