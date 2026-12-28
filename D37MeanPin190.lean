module
public import D37MeanLiteral
import D37MeanPin192
meta import D37MeanPin192

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin190 : Bundle := rowCandidate% make row192 192 2
def row190 := pin190.val 190
theorem edge190 : row190 M = 0 := by decide +kernel
#print axioms edge190
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
