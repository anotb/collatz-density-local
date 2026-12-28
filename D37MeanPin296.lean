module
public import D37MeanLiteral
import D37MeanPin298
meta import D37MeanPin298

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin296 : Bundle := rowCandidate% make row298 298 2
def row296 := pin296.val 296
theorem edge296 : row296 M = 0 := by decide +kernel
#print axioms edge296
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
