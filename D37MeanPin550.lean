module
public import D37MeanLiteral
import D37MeanPin552
meta import D37MeanPin552

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin550 : Bundle := rowCandidate% make row552 552 2
def row550 := pin550.val 550
theorem edge550 : row550 M = 0 := by decide +kernel
#print axioms edge550
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
