module
public import D37ProfileData

/-! Three-lift source at exponent 463/500. The numeric profile itself
is supplied separately in the packed pages. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Profile.SeedRise
set_option exponentiation.threshold 500000

def rule : Config :=
  ⟨129140163, 1280000, 1610612736, R, 74358792, 390751257, 205658473,
    680200000, 879000000000000⟩

theorem lower_peak : 2^761 * rule.peak^3125 ≤ (3*R)^3125 := by decide +kernel
theorem trits : 3*rule.n = 3^18 := by decide

#print axioms lower_peak
#print axioms trits
end CollatzLocal.Narrow.DensityRoute.Port.Profile.SeedRise
end
