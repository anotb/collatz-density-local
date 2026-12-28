module
public import D37MeanLiteral
import D37MeanPin414
meta import D37MeanPin414

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin412 : Bundle := rowCandidate% make row414 414 2
def row412 := pin412.val 412
theorem edge412 : row412 M = 0 := by decide +kernel
#print axioms edge412
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
