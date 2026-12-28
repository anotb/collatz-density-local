module
public import D37MeanLiteral
import D37MeanPin314
meta import D37MeanPin314

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin312 : Bundle := rowCandidate% make row314 314 2
def row312 := pin312.val 312
theorem edge312 : row312 M = 0 := by decide +kernel
#print axioms edge312
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
