module
public import D37MeanLiteral
import D37MeanPin128
meta import D37MeanPin128

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin127 : Bundle := rowCandidate% make row128 128 1
def row127 := pin127.val 127
theorem edge127 : row127 M = 0 := by decide +kernel
#print axioms edge127
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
