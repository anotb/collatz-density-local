module
public import D37MeanLiteral
import D37MeanPin178
meta import D37MeanPin178

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin176 : Bundle := rowCandidate% make row178 178 2
def row176 := pin176.val 176
theorem edge176 : row176 M = 0 := by decide +kernel
#print axioms edge176
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
