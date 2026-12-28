module
public import D37MeanLiteral
import D37MeanPin428
meta import D37MeanPin428

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin426 : Bundle := rowCandidate% make row428 428 2
def row426 := pin426.val 426
theorem edge426 : row426 M = 0 := by decide +kernel
#print axioms edge426
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
