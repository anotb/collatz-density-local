module
public import D37MeanLiteral
import D37MeanPin112
meta import D37MeanPin112

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin111 : Bundle := rowCandidate% make row112 112 1
def row111 := pin111.val 111
theorem edge111 : row111 M = 0 := by decide +kernel
#print axioms edge111
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
