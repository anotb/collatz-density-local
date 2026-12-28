module
public import D37MeanLiteral
import D37MeanPin188
meta import D37MeanPin188

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin186 : Bundle := rowCandidate% make row188 188 2
def row186 := pin186.val 186
theorem edge186 : row186 M = 0 := by decide +kernel
#print axioms edge186
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
