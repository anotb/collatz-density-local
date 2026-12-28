module
public import D37MeanLiteral
import D37MeanPin432
meta import D37MeanPin432

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin430 : Bundle := rowCandidate% make row432 432 2
def row430 := pin430.val 430
theorem edge430 : row430 M = 0 := by decide +kernel
#print axioms edge430
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
