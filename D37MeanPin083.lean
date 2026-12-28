module
public import D37MeanLiteral
import D37MeanPin084
meta import D37MeanPin084

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin83 : Bundle := rowCandidate% make row84 84 1
def row83 := pin83.val 83
theorem edge83 : row83 M = 0 := by decide +kernel
#print axioms edge83
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
