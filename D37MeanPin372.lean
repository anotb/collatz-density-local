module
public import D37MeanLiteral
import D37MeanPin374
meta import D37MeanPin374

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin372 : Bundle := rowCandidate% make row374 374 2
def row372 := pin372.val 372
theorem edge372 : row372 M = 0 := by decide +kernel
#print axioms edge372
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
