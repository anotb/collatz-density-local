module
public import D37MeanLiteral
import D37MeanPin210
meta import D37MeanPin210

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin208 : Bundle := rowCandidate% make row210 210 2
def row208 := pin208.val 208
theorem edge208 : row208 M = 0 := by decide +kernel
#print axioms edge208
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
