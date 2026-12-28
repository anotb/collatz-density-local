module
public import D37MeanLiteral
import D37MeanPin190
meta import D37MeanPin190

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin188 : Bundle := rowCandidate% make row190 190 2
def row188 := pin188.val 188
theorem edge188 : row188 M = 0 := by decide +kernel
#print axioms edge188
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
