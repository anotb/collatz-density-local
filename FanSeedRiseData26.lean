module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item235 : Nat → Nat := seed17% "c0235.dat"

theorem checked235 : tested item235 2563410116096 := by
  constructor <;> decide +kernel

noncomputable def item236 : Nat → Nat := seed17% "c0236.dat"

theorem checked236 : tested item236 12688907838464 := by
  constructor <;> decide +kernel

noncomputable def item238 : Nat → Nat := seed17% "c0238.dat"

theorem checked238 : tested item238 7811515957888 := by
  constructor <;> decide +kernel

noncomputable def item239 : Nat → Nat := seed17% "c0239.dat"

theorem checked239 : tested item239 1573274493568 := by
  constructor <;> decide +kernel

noncomputable def item241 : Nat → Nat := seed17% "c0241.dat"

theorem checked241 : tested item241 4092626387648 := by
  constructor <;> decide +kernel

noncomputable def item242 : Nat → Nat := seed17% "c0242.dat"

theorem checked242 : tested item242 25814262889472 := by
  constructor <;> decide +kernel

#print axioms checked242

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
