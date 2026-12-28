module
public import D37MeanLiteral
import D37MeanPin400
meta import D37MeanPin400

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin398 : Bundle := rowCandidate% make row400 400 2
def row398 := pin398.val 398
theorem edge398 : row398 M = 0 := by decide +kernel
#print axioms edge398
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
