module
public import D37MeanLiteral
import D37MeanPin406
meta import D37MeanPin406

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin404 : Bundle := rowCandidate% make row406 406 2
def row404 := pin404.val 404
theorem edge404 : row404 M = 0 := by decide +kernel
#print axioms edge404
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
