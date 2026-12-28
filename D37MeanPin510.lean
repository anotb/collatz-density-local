module
public import D37MeanLiteral
import D37MeanPin512
meta import D37MeanPin512

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin510 : Bundle := rowCandidate% make row512 512 2
def row510 := pin510.val 510
theorem edge510 : row510 M = 0 := by decide +kernel
#print axioms edge510
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
