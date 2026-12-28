module
public import D37MeanLink
public meta import D37MeanFrame

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 150000000
def pin586 : Bundle := eval% make source0 588 2
def row586 := pin586.val 586
theorem edge586 : row586 M = 0 := by decide +kernel
#print axioms edge586
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
