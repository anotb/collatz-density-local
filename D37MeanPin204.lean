module
public import D37MeanLiteral
import D37MeanPin332
meta import D37MeanPin332

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin204 : Bundle := rowCandidate% make row332 332 128
def row204 := pin204.val 204
theorem edge204 : row204 M = 0 := by decide +kernel
#print axioms edge204
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
