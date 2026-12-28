module
public import D37MeanLiteral
import D37MeanPin150
meta import D37MeanPin150

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin148 : Bundle := rowCandidate% make row150 150 2
def row148 := pin148.val 148
theorem edge148 : row148 M = 0 := by decide +kernel
#print axioms edge148
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
