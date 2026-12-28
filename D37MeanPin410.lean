module
public import D37MeanLiteral
import D37MeanPin412
meta import D37MeanPin412

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin410 : Bundle := rowCandidate% make row412 412 2
def row410 := pin410.val 410
theorem edge410 : row410 M = 0 := by decide +kernel
#print axioms edge410
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
