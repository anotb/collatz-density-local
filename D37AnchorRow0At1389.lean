module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem cell0_1389 : block 0 1389 3 := by decide +kernel

theorem Row0At1389 : block 0 1389 3 :=
  cell0_1389
#print axioms Row0At1389
end CollatzLocal.AnchorRaw
end
