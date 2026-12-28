module
public import D37MeanLiteral
import D37MeanPin152
meta import D37MeanPin152

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin150 : Bundle := rowCandidate% make row152 152 2
def row150 := pin150.val 150
theorem edge150 : row150 M = 0 := by decide +kernel
#print axioms edge150
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
