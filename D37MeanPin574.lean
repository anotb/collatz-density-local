module
public import D37MeanLiteral
import D37MeanPin576
meta import D37MeanPin576

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin574 : Bundle := rowCandidate% make row576 576 2
def row574 := pin574.val 574
theorem edge574 : row574 M = 0 := by decide +kernel
#print axioms edge574
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
