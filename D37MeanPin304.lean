module
public import D37MeanLiteral
import D37MeanPin306
meta import D37MeanPin306

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin304 : Bundle := rowCandidate% make row306 306 2
def row304 := pin304.val 304
theorem edge304 : row304 M = 0 := by decide +kernel
#print axioms edge304
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
