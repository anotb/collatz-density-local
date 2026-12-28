module
public import D37MeanLiteral
import D37MeanPin344
meta import D37MeanPin344

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin342 : Bundle := rowCandidate% make row344 344 2
def row342 := pin342.val 342
theorem edge342 : row342 M = 0 := by decide +kernel
#print axioms edge342
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
