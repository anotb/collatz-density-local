module
public import D37SeedWord

/-! Bit-parallel upper histogram checks. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Seed.Peel

set_option exponentiation.threshold 110000
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem rank36 : works 36 = true := by decide +kernel
#print axioms rank36
theorem rank35 : works 35 = true := by decide +kernel
#print axioms rank35
theorem rank34 : works 34 = true := by decide +kernel
#print axioms rank34
theorem rank33 : works 33 = true := by decide +kernel
#print axioms rank33
theorem rank32 : works 32 = true := by decide +kernel
#print axioms rank32
theorem rank38 : works 38 = true := by decide +kernel
#print axioms rank38
theorem rank31 : works 31 = true := by decide +kernel
#print axioms rank31
theorem rank30 : works 30 = true := by decide +kernel
#print axioms rank30
end CollatzLocal.Narrow.DensityRoute.Port.Seed.Peel
end
