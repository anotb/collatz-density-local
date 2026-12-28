module
public import D37MeanLiteral
import D37MeanPin103
meta import D37MeanPin103

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin102 : Bundle := rowCandidate% make row103 103 1
def row102 := pin102.val 102
theorem edge102 : row102 M = 0 := by decide +kernel
#print axioms edge102
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
