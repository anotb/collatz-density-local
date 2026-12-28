module
public import D37MeanLiteral
import D37MeanPin182
meta import D37MeanPin182

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin180 : Bundle := rowCandidate% make row182 182 2
def row180 := pin180.val 180
theorem edge180 : row180 M = 0 := by decide +kernel
#print axioms edge180
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
