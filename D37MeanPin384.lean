module
public import D37MeanLiteral
import D37MeanPin386
meta import D37MeanPin386

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin384 : Bundle := rowCandidate% make row386 386 2
def row384 := pin384.val 384
theorem edge384 : row384 M = 0 := by decide +kernel
#print axioms edge384
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
