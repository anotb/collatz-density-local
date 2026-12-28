module
public import D37MeanLiteral
import D37MeanPin096
meta import D37MeanPin096

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin95 : Bundle := rowCandidate% make row96 96 1
def row95 := pin95.val 95
theorem edge95 : row95 M = 0 := by decide +kernel
#print axioms edge95
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
