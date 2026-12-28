module
public import D37MeanLiteral
import D37MeanPin468
meta import D37MeanPin468

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin466 : Bundle := rowCandidate% make row468 468 2
def row466 := pin466.val 466
theorem edge466 : row466 M = 0 := by decide +kernel
#print axioms edge466
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
