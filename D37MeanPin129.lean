module
public import D37MeanLiteral
import D37MeanPin130
meta import D37MeanPin130

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin129 : Bundle := rowCandidate% make row130 130 1
def row129 := pin129.val 129
theorem edge129 : row129 M = 0 := by decide +kernel
#print axioms edge129
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
