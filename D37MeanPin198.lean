module
public import D37MeanLiteral
import D37MeanPin200
meta import D37MeanPin200

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin198 : Bundle := rowCandidate% make row200 200 2
def row198 := pin198.val 198
theorem edge198 : row198 M = 0 := by decide +kernel
#print axioms edge198
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
