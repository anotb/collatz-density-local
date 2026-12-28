module
public import D37MeanLiteral
import D37MeanPin082
meta import D37MeanPin082

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin81 : Bundle := rowCandidate% make row82 82 1
def row81 := pin81.val 81
theorem edge81 : row81 M = 0 := by decide +kernel
#print axioms edge81
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
