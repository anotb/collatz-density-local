module
public import D37MeanLiteral
import D37MeanPin322
meta import D37MeanPin322

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin320 : Bundle := rowCandidate% make row322 322 2
def row320 := pin320.val 320
theorem edge320 : row320 M = 0 := by decide +kernel
#print axioms edge320
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
