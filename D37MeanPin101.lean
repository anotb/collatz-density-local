module
public import D37MeanLiteral
import D37MeanPin102
meta import D37MeanPin102

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin101 : Bundle := rowCandidate% make row102 102 1
def row101 := pin101.val 101
theorem edge101 : row101 M = 0 := by decide +kernel
#print axioms edge101
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
