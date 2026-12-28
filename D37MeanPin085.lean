module
public import D37MeanLiteral
import D37MeanPin086
meta import D37MeanPin086

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin85 : Bundle := rowCandidate% make row86 86 1
def row85 := pin85.val 85
theorem edge85 : row85 M = 0 := by decide +kernel
#print axioms edge85
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
