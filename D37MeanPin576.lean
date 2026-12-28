module
public import D37MeanLiteral
import D37MeanPin578
meta import D37MeanPin578

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin576 : Bundle := rowCandidate% make row578 578 2
def row576 := pin576.val 576
theorem edge576 : row576 M = 0 := by decide +kernel
#print axioms edge576
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
