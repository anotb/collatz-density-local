module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item55 : Nat → Nat := seed17% "c0055.dat"

theorem checked55 : tested item55 2701279637504 := by
  constructor <;> decide +kernel

noncomputable def item56 : Nat → Nat := seed17% "c0056.dat"

theorem checked56 : tested item56 7993074152576 := by
  constructor <;> decide +kernel

noncomputable def item58 : Nat → Nat := seed17% "c0058.dat"

theorem checked58 : tested item58 4808489064000 := by
  constructor <;> decide +kernel

noncomputable def item59 : Nat → Nat := seed17% "c0059.dat"

theorem checked59 : tested item59 4018902059968 := by
  constructor <;> decide +kernel

noncomputable def item61 : Nat → Nat := seed17% "c0061.dat"

theorem checked61 : tested item61 2633489898240 := by
  constructor <;> decide +kernel

noncomputable def item62 : Nat → Nat := seed17% "c0062.dat"

theorem checked62 : tested item62 3532121660672 := by
  constructor <;> decide +kernel

#print axioms checked62

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
