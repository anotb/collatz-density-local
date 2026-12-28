module
public import D37MeanLiteral
import D37MeanPin176
meta import D37MeanPin176

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin174 : Bundle := rowCandidate% make row176 176 2
def row174 := pin174.val 174
theorem edge174 : row174 M = 0 := by decide +kernel
#print axioms edge174
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
