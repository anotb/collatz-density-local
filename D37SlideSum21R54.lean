module
public import D37SlideRaw
public import D37NoiseRawJoin
@[expose] public section
namespace CollatzLocal.SlideRaw
open NoiseRaw
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000

theorem pay21_54 : ∀ i < 4, Test set21 (54+i) := by decide +kernel

#print axioms pay21_54
end CollatzLocal.SlideRaw
end
