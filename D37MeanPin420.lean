module
public import D37MeanLiteral
import D37MeanPin422
meta import D37MeanPin422

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin420 : Bundle := rowCandidate% make row422 422 2
def row420 := pin420.val 420
theorem edge420 : row420 M = 0 := by decide +kernel
#print axioms edge420
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
