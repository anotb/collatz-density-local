module
public import D37MeanLiteral
import D37MeanPin160
meta import D37MeanPin160

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin158 : Bundle := rowCandidate% make row160 160 2
def row158 := pin158.val 158
theorem edge158 : row158 M = 0 := by decide +kernel
#print axioms edge158
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
