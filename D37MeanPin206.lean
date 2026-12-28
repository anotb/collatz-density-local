module
public import D37MeanLiteral
import D37MeanPin208
meta import D37MeanPin208

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin206 : Bundle := rowCandidate% make row208 208 2
def row206 := pin206.val 206
theorem edge206 : row206 M = 0 := by decide +kernel
#print axioms edge206
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
