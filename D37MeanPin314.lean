module
public import D37MeanLiteral
import D37MeanPin316
meta import D37MeanPin316

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin314 : Bundle := rowCandidate% make row316 316 2
def row314 := pin314.val 314
theorem edge314 : row314 M = 0 := by decide +kernel
#print axioms edge314
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
