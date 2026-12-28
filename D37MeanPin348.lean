module
public import D37MeanLiteral
import D37MeanPin350
meta import D37MeanPin350

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin348 : Bundle := rowCandidate% make row350 350 2
def row348 := pin348.val 348
theorem edge348 : row348 M = 0 := by decide +kernel
#print axioms edge348
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
