module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem fair2_0 : honest 2 0 := by decide +kernel
theorem fair2_1 : honest 2 1 := by decide +kernel
theorem fair2_2 : honest 2 2 := by decide +kernel
theorem fair2_3 : honest 2 3 := by decide +kernel
theorem fair2_4 : honest 2 4 := by decide +kernel
theorem fair2_5 : honest 2 5 := by decide +kernel
theorem fair2_6 : honest 2 6 := by decide +kernel
theorem fair2_7 : honest 2 7 := by decide +kernel
#print axioms fair2_7
end CollatzLocal.AnchorRaw
end
