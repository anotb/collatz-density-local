module
public import D37MeanLiteral
import D37MeanPin416
meta import D37MeanPin416

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin414 : Bundle := rowCandidate% make row416 416 2
def row414 := pin414.val 414
theorem edge414 : row414 M = 0 := by decide +kernel
#print axioms edge414
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
