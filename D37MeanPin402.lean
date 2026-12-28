module
public import D37MeanLiteral
import D37MeanPin404
meta import D37MeanPin404

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin402 : Bundle := rowCandidate% make row404 404 2
def row402 := pin402.val 402
theorem edge402 : row402 M = 0 := by decide +kernel
#print axioms edge402
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
