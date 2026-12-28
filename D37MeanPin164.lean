module
public import D37MeanLiteral
import D37MeanPin166
meta import D37MeanPin166

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin164 : Bundle := rowCandidate% make row166 166 2
def row164 := pin164.val 164
theorem edge164 : row164 M = 0 := by decide +kernel
#print axioms edge164
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
