module
public import D37MeanLiteral
import D37MeanPin460
meta import D37MeanPin460

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin332 : Bundle := rowCandidate% make row460 460 128
def row332 := pin332.val 332
theorem edge332 : row332 M = 0 := by decide +kernel
#print axioms edge332
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
