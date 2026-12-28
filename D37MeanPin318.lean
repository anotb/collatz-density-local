module
public import D37MeanLiteral
import D37MeanPin320
meta import D37MeanPin320

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin318 : Bundle := rowCandidate% make row320 320 2
def row318 := pin318.val 318
theorem edge318 : row318 M = 0 := by decide +kernel
#print axioms edge318
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
