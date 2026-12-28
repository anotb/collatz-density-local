module
public import D37MeanLiteral
import D37MeanPin304
meta import D37MeanPin304

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin302 : Bundle := rowCandidate% make row304 304 2
def row302 := pin302.val 302
theorem edge302 : row302 M = 0 := by decide +kernel
#print axioms edge302
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
