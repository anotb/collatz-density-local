module
public import D37MeanLiteral
import D37MeanPin328
meta import D37MeanPin328

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin326 : Bundle := rowCandidate% make row328 328 2
def row326 := pin326.val 326
theorem edge326 : row326 M = 0 := by decide +kernel
#print axioms edge326
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
