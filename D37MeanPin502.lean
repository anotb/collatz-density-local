module
public import D37MeanLiteral
import D37MeanPin504
meta import D37MeanPin504

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin502 : Bundle := rowCandidate% make row504 504 2
def row502 := pin502.val 502
theorem edge502 : row502 M = 0 := by decide +kernel
#print axioms edge502
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
