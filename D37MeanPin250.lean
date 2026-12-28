module
public import D37MeanLiteral
import D37MeanPin252
meta import D37MeanPin252

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin250 : Bundle := rowCandidate% make row252 252 2
def row250 := pin250.val 250
theorem edge250 : row250 M = 0 := by decide +kernel
#print axioms edge250
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
