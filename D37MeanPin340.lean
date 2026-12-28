module
public import D37MeanLiteral
import D37MeanPin342
meta import D37MeanPin342

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin340 : Bundle := rowCandidate% make row342 342 2
def row340 := pin340.val 340
theorem edge340 : row340 M = 0 := by decide +kernel
#print axioms edge340
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
