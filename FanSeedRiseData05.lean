module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item46 : Nat → Nat := seed17% "c0046.dat"

theorem checked46 : tested item46 2261401934784 := by
  constructor <;> decide +kernel

noncomputable def item47 : Nat → Nat := seed17% "c0047.dat"

theorem checked47 : tested item47 6699927033216 := by
  constructor <;> decide +kernel

noncomputable def item49 : Nat → Nat := seed17% "c0049.dat"

theorem checked49 : tested item49 3922471145792 := by
  constructor <;> decide +kernel

noncomputable def item50 : Nat → Nat := seed17% "c0050.dat"

theorem checked50 : tested item50 1916930273056 := by
  constructor <;> decide +kernel

noncomputable def item52 : Nat → Nat := seed17% "c0052.dat"

theorem checked52 : tested item52 2898182456192 := by
  constructor <;> decide +kernel

noncomputable def item53 : Nat → Nat := seed17% "c0053.dat"

theorem checked53 : tested item53 3918570849216 := by
  constructor <;> decide +kernel

#print axioms checked53

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
