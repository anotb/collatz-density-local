module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item100 : Nat → Nat := seed17% "c0100.dat"

theorem checked100 : tested item100 2277385517504 := by
  constructor <;> decide +kernel

noncomputable def item101 : Nat → Nat := seed17% "c0101.dat"

theorem checked101 : tested item101 10020930481920 := by
  constructor <;> decide +kernel

noncomputable def item103 : Nat → Nat := seed17% "c0103.dat"

theorem checked103 : tested item103 7712584500864 := by
  constructor <;> decide +kernel

noncomputable def item104 : Nat → Nat := seed17% "c0104.dat"

theorem checked104 : tested item104 1563997470240 := by
  constructor <;> decide +kernel

noncomputable def item106 : Nat → Nat := seed17% "c0106.dat"

theorem checked106 : tested item106 6464889234048 := by
  constructor <;> decide +kernel

noncomputable def item107 : Nat → Nat := seed17% "c0107.dat"

theorem checked107 : tested item107 21058069860608 := by
  constructor <;> decide +kernel

#print axioms checked107

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
