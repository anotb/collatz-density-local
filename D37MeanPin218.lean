module
public import D37MeanLiteral
import D37MeanPin220
meta import D37MeanPin220

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin218 : Bundle := rowCandidate% make row220 220 2
def row218 := pin218.val 218
theorem edge218 : row218 M = 0 := by decide +kernel
#print axioms edge218
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
