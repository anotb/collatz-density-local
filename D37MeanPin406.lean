module
public import D37MeanLiteral
import D37MeanPin408
meta import D37MeanPin408

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin406 : Bundle := rowCandidate% make row408 408 2
def row406 := pin406.val 406
theorem edge406 : row406 M = 0 := by decide +kernel
#print axioms edge406
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
