module
public import D37MeanLiteral
import D37MeanPin346
meta import D37MeanPin346

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin344 : Bundle := rowCandidate% make row346 346 2
def row344 := pin344.val 344
theorem edge344 : row344 M = 0 := by decide +kernel
#print axioms edge344
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
