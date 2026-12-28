module
public import D37MeanLiteral
import D37MeanPin228
meta import D37MeanPin228

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin226 : Bundle := rowCandidate% make row228 228 2
def row226 := pin226.val 226
theorem edge226 : row226 M = 0 := by decide +kernel
#print axioms edge226
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
