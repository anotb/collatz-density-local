module
public import D37MeanLiteral
import D37MeanPin148
meta import D37MeanPin148

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin146 : Bundle := rowCandidate% make row148 148 2
def row146 := pin146.val 146
theorem edge146 : row146 M = 0 := by decide +kernel
#print axioms edge146
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
