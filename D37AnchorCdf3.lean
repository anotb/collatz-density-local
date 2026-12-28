module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem fair3_0 : honest 3 0 := by decide +kernel
theorem fair3_1 : honest 3 1 := by decide +kernel
theorem fair3_2 : honest 3 2 := by decide +kernel
theorem fair3_3 : honest 3 3 := by decide +kernel
theorem fair3_4 : honest 3 4 := by decide +kernel
theorem fair3_5 : honest 3 5 := by decide +kernel
theorem fair3_6 : honest 3 6 := by decide +kernel
theorem fair3_7 : honest 3 7 := by decide +kernel
#print axioms fair3_7
end CollatzLocal.AnchorRaw
end
