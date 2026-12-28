module
public import D37MeanLiteral
import D37MeanPin324
meta import D37MeanPin324

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin322 : Bundle := rowCandidate% make row324 324 2
def row322 := pin322.val 322
theorem edge322 : row322 M = 0 := by decide +kernel
#print axioms edge322
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
