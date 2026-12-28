module
public import D37MeanLiteral
import D37MeanPin420
meta import D37MeanPin420

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin418 : Bundle := rowCandidate% make row420 420 2
def row418 := pin418.val 418
theorem edge418 : row418 M = 0 := by decide +kernel
#print axioms edge418
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
