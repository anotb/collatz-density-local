module
public import D37MeanLiteral
import D37MeanPin318
meta import D37MeanPin318

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin316 : Bundle := rowCandidate% make row318 318 2
def row316 := pin316.val 316
theorem edge316 : row316 M = 0 := by decide +kernel
#print axioms edge316
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
