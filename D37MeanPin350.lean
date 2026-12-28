module
public import D37MeanLiteral
import D37MeanPin352
meta import D37MeanPin352

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin350 : Bundle := rowCandidate% make row352 352 2
def row350 := pin350.val 350
theorem edge350 : row350 M = 0 := by decide +kernel
#print axioms edge350
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
