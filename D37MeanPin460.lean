module
public import D37MeanLink
public meta import D37MeanFrame

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000000
def pin460 : Bundle := eval% make source0 588 128
def row460 := pin460.val 460
theorem edge460 : row460 M = 0 := by decide +kernel
#print axioms edge460
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Transport
end
