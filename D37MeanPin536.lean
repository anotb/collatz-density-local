module
public import D37MeanLiteral
import D37MeanPin538
meta import D37MeanPin538

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin536 : Bundle := rowCandidate% make row538 538 2
def row536 := pin536.val 536
theorem edge536 : row536 M = 0 := by decide +kernel
#print axioms edge536
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
