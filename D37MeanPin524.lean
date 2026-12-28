module
public import D37MeanLink
public meta import D37MeanFrame

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin524 : Bundle := eval% make source0 588 64
def row524 := pin524.val 524
theorem edge524 : row524 M = 0 := by decide +kernel
#print axioms edge524
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
