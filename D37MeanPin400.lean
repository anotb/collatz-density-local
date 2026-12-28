module
public import D37MeanLiteral
import D37MeanPin402
meta import D37MeanPin402

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin400 : Bundle := rowCandidate% make row402 402 2
def row400 := pin400.val 400
theorem edge400 : row400 M = 0 := by decide +kernel
#print axioms edge400
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
