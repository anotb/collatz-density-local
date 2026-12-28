module
public import D37MeanLiteral
import D37MeanPin184
meta import D37MeanPin184

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin182 : Bundle := rowCandidate% make row184 184 2
def row182 := pin182.val 182
theorem edge182 : row182 M = 0 := by decide +kernel
#print axioms edge182
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
