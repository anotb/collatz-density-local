module
public import D37MeanLink
public meta import D37MeanFrame
import D37MeanPin586
public meta import D37MeanPin586

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin584 : Bundle := eval% make row586 586 2
def row584 := pin584.val 584
theorem edge584 : row584 M = 0 := by decide +kernel
#print axioms edge584
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
