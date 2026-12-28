module
public import D37MeanLiteral
import D37MeanPin230
meta import D37MeanPin230

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin228 : Bundle := rowCandidate% make row230 230 2
def row228 := pin228.val 228
theorem edge228 : row228 M = 0 := by decide +kernel
#print axioms edge228
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
