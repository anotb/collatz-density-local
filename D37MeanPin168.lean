module
public import D37MeanLiteral
import D37MeanPin170
meta import D37MeanPin170

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin168 : Bundle := rowCandidate% make row170 170 2
def row168 := pin168.val 168
theorem edge168 : row168 M = 0 := by decide +kernel
#print axioms edge168
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
