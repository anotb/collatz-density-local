module
public import D37MeanLiteral
import D37MeanPin154
meta import D37MeanPin154

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin152 : Bundle := rowCandidate% make row154 154 2
def row152 := pin152.val 152
theorem edge152 : row152 M = 0 := by decide +kernel
#print axioms edge152
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
