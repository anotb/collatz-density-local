module
public import D37MeanLiteral
import D37MeanPin087
meta import D37MeanPin087

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin86 : Bundle := rowCandidate% make row87 87 1
def row86 := pin86.val 86
theorem edge86 : row86 M = 0 := by decide +kernel
#print axioms edge86
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
