module
public import D37MeanLiteral
import D37MeanPin566
meta import D37MeanPin566

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin564 : Bundle := rowCandidate% make row566 566 2
def row564 := pin564.val 564
theorem edge564 : row564 M = 0 := by decide +kernel
#print axioms edge564
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
