module
public import D37MeanLiteral
import D37MeanPin091
meta import D37MeanPin091

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin90 : Bundle := rowCandidate% make row91 91 1
def row90 := pin90.val 90
theorem edge90 : row90 M = 0 := by decide +kernel
#print axioms edge90
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
