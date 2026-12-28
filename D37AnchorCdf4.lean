module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem fair4_0 : honest 4 0 := by decide +kernel
theorem fair4_1 : honest 4 1 := by decide +kernel
theorem fair4_2 : honest 4 2 := by decide +kernel
theorem fair4_3 : honest 4 3 := by decide +kernel
theorem fair4_4 : honest 4 4 := by decide +kernel
theorem fair4_5 : honest 4 5 := by decide +kernel
theorem fair4_6 : honest 4 6 := by decide +kernel
theorem fair4_7 : honest 4 7 := by decide +kernel
#print axioms fair4_7
end CollatzLocal.AnchorRaw
end
