module
public import D37MeanLiteral
import D37MeanPin100
meta import D37MeanPin100

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin99 : Bundle := rowCandidate% make row100 100 1
def row99 := pin99.val 99
theorem edge99 : row99 M = 0 := by decide +kernel
#print axioms edge99
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
