module
public import D37MeanLiteral
import D37MeanPin452
meta import D37MeanPin452

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin450 : Bundle := rowCandidate% make row452 452 2
def row450 := pin450.val 450
theorem edge450 : row450 M = 0 := by decide +kernel
#print axioms edge450
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
