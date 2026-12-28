module
public import D37MeanLiteral
import D37MeanPin204
meta import D37MeanPin204

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin107 : Bundle := rowCandidate% make row204 204 97
def row107 := pin107.val 107
theorem edge107 : row107 M = 0 := by decide +kernel
#print axioms edge107
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
