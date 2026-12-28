module
public import D37MeanLiteral
import D37MeanPin260
meta import D37MeanPin260

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin258 : Bundle := rowCandidate% make row260 260 2
def row258 := pin258.val 258
theorem edge258 : row258 M = 0 := by decide +kernel
#print axioms edge258
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
