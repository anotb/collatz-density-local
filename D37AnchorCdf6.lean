module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem fair6_0 : honest 6 0 := by decide +kernel
theorem fair6_1 : honest 6 1 := by decide +kernel
theorem fair6_2 : honest 6 2 := by decide +kernel
theorem fair6_3 : honest 6 3 := by decide +kernel
theorem fair6_4 : honest 6 4 := by decide +kernel
theorem fair6_5 : honest 6 5 := by decide +kernel
theorem fair6_6 : honest 6 6 := by decide +kernel
theorem fair6_7 : honest 6 7 := by decide +kernel
#print axioms fair6_7
end CollatzLocal.AnchorRaw
end
