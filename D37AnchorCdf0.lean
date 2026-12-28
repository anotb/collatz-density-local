module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem fair0_0 : honest 0 0 := by decide +kernel
theorem fair0_1 : honest 0 1 := by decide +kernel
theorem fair0_2 : honest 0 2 := by decide +kernel
theorem fair0_3 : honest 0 3 := by decide +kernel
theorem fair0_4 : honest 0 4 := by decide +kernel
theorem fair0_5 : honest 0 5 := by decide +kernel
theorem fair0_6 : honest 0 6 := by decide +kernel
theorem fair0_7 : honest 0 7 := by decide +kernel
#print axioms fair0_7
end CollatzLocal.AnchorRaw
end
