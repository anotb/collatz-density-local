module
public import D37MeanLiteral
import D37MeanPin294
meta import D37MeanPin294

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin292 : Bundle := rowCandidate% make row294 294 2
def row292 := pin292.val 292
theorem edge292 : row292 M = 0 := by decide +kernel
#print axioms edge292
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
