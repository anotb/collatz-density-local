module
public import D37MeanLiteral
import D37MeanPin418
meta import D37MeanPin418

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin416 : Bundle := rowCandidate% make row418 418 2
def row416 := pin416.val 416
theorem edge416 : row416 M = 0 := by decide +kernel
#print axioms edge416
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
