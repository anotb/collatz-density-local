module
public import D37MeanLiteral
import D37MeanPin348
meta import D37MeanPin348

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin346 : Bundle := rowCandidate% make row348 348 2
def row346 := pin346.val 346
theorem edge346 : row346 M = 0 := by decide +kernel
#print axioms edge346
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
