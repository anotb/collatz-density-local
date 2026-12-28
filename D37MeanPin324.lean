module
public import D37MeanLiteral
import D37MeanPin326
meta import D37MeanPin326

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin324 : Bundle := rowCandidate% make row326 326 2
def row324 := pin324.val 324
theorem edge324 : row324 M = 0 := by decide +kernel
#print axioms edge324
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
