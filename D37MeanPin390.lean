module
public import D37MeanLiteral
import D37MeanPin392
meta import D37MeanPin392

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin390 : Bundle := rowCandidate% make row392 392 2
def row390 := pin390.val 390
theorem edge390 : row390 M = 0 := by decide +kernel
#print axioms edge390
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
