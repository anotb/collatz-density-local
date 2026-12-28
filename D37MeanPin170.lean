module
public import D37MeanLiteral
import D37MeanPin172
meta import D37MeanPin172

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin170 : Bundle := rowCandidate% make row172 172 2
def row170 := pin170.val 170
theorem edge170 : row170 M = 0 := by decide +kernel
#print axioms edge170
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
