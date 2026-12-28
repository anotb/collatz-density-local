module
public import D37MeanLiteral
import D37MeanPin580
meta import D37MeanPin580

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin578 : Bundle := rowCandidate% make row580 580 2
def row578 := pin578.val 578
theorem edge578 : row578 M = 0 := by decide +kernel
#print axioms edge578
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
