module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item136 : Nat → Nat := seed17% "c0136.dat"

theorem checked136 : tested item136 3394451911232 := by
  constructor <;> decide +kernel

noncomputable def item137 : Nat → Nat := seed17% "c0137.dat"

theorem checked137 : tested item137 12269784644480 := by
  constructor <;> decide +kernel

noncomputable def item139 : Nat → Nat := seed17% "c0139.dat"

theorem checked139 : tested item139 3857087188352 := by
  constructor <;> decide +kernel

noncomputable def item140 : Nat → Nat := seed17% "c0140.dat"

theorem checked140 : tested item140 1957220504320 := by
  constructor <;> decide +kernel

noncomputable def item142 : Nat → Nat := seed17% "c0142.dat"

theorem checked142 : tested item142 2316785828480 := by
  constructor <;> decide +kernel

noncomputable def item143 : Nat → Nat := seed17% "c0143.dat"

theorem checked143 : tested item143 4582227369856 := by
  constructor <;> decide +kernel

#print axioms checked143

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
