module
public import D37MeanLiteral
import D37MeanPin194
meta import D37MeanPin194

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin192 : Bundle := rowCandidate% make row194 194 2
def row192 := pin192.val 192
theorem edge192 : row192 M = 0 := by decide +kernel
#print axioms edge192
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
