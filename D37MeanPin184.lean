module
public import D37MeanLiteral
import D37MeanPin186
meta import D37MeanPin186

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin184 : Bundle := rowCandidate% make row186 186 2
def row184 := pin184.val 184
theorem edge184 : row184 M = 0 := by decide +kernel
#print axioms edge184
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
