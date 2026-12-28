module
public import D37MeanLiteral
import D37MeanPin464
meta import D37MeanPin464

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin462 : Bundle := rowCandidate% make row464 464 2
def row462 := pin462.val 462
theorem edge462 : row462 M = 0 := by decide +kernel
#print axioms edge462
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
