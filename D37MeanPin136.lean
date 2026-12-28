module
public import D37MeanLiteral
import D37MeanPin137
meta import D37MeanPin137

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin136 : Bundle := rowCandidate% make row137 137 1
def row136 := pin136.val 136
theorem edge136 : row136 M = 0 := by decide +kernel
#print axioms edge136
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
