module
public import D37MeanLiteral
import D37MeanPin472
meta import D37MeanPin472

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin470 : Bundle := rowCandidate% make row472 472 2
def row470 := pin470.val 470
theorem edge470 : row470 M = 0 := by decide +kernel
#print axioms edge470
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
