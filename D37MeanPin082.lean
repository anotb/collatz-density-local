module
public import D37MeanLiteral
import D37MeanPin083
meta import D37MeanPin083

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin82 : Bundle := rowCandidate% make row83 83 1
def row82 := pin82.val 82
theorem edge82 : row82 M = 0 := by decide +kernel
#print axioms edge82
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
