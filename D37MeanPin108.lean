module
public import D37MeanLiteral
import D37MeanPin109
meta import D37MeanPin109

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin108 : Bundle := rowCandidate% make row109 109 1
def row108 := pin108.val 108
theorem edge108 : row108 M = 0 := by decide +kernel
#print axioms edge108
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
