module
public import D37AnchorMerge

@[expose] public section
namespace CollatzLocal.AnchorRaw
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 2000000
theorem fair1_0 : honest 1 0 := by decide +kernel
theorem fair1_1 : honest 1 1 := by decide +kernel
theorem fair1_2 : honest 1 2 := by decide +kernel
theorem fair1_3 : honest 1 3 := by decide +kernel
theorem fair1_4 : honest 1 4 := by decide +kernel
theorem fair1_5 : honest 1 5 := by decide +kernel
theorem fair1_6 : honest 1 6 := by decide +kernel
theorem fair1_7 : honest 1 7 := by decide +kernel
#print axioms fair1_7
end CollatzLocal.AnchorRaw
end
