module
public import D37MeanLiteral
import D37MeanPin502
meta import D37MeanPin502

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin500 : Bundle := rowCandidate% make row502 502 2
def row500 := pin500.val 500
theorem edge500 : row500 M = 0 := by decide +kernel
#print axioms edge500
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
