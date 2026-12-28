module
public import D37MeanLiteral
import D37MeanPin202
meta import D37MeanPin202

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin200 : Bundle := rowCandidate% make row202 202 2
def row200 := pin200.val 200
theorem edge200 : row200 M = 0 := by decide +kernel
#print axioms edge200
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
