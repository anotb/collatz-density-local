module
public import D37MeanLiteral
import D37MeanPin388
meta import D37MeanPin388

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin386 : Bundle := rowCandidate% make row388 388 2
def row386 := pin386.val 386
theorem edge386 : row386 M = 0 := by decide +kernel
#print axioms edge386
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
