module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem fair5_0 : honest 5 0 := by decide +kernel
theorem fair5_1 : honest 5 1 := by decide +kernel
theorem fair5_2 : honest 5 2 := by decide +kernel
theorem fair5_3 : honest 5 3 := by decide +kernel
theorem fair5_4 : honest 5 4 := by decide +kernel
theorem fair5_5 : honest 5 5 := by decide +kernel
theorem fair5_6 : honest 5 6 := by decide +kernel
theorem fair5_7 : honest 5 7 := by decide +kernel
#print axioms fair5_7
end CollatzLocal.AnchorRaw
end
