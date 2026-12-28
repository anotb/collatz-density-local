module
public import D37MeanLiteral
import D37MeanPin097
meta import D37MeanPin097

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin96 : Bundle := rowCandidate% make row97 97 1
def row96 := pin96.val 96
theorem edge96 : row96 M = 0 := by decide +kernel
#print axioms edge96
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
