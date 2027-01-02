module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item172 : Nat → Nat := seed17% "c0172.dat"

theorem checked172 : tested item172 5623372454656 := by
  constructor <;> decide +kernel

noncomputable def item173 : Nat → Nat := seed17% "c0173.dat"

theorem checked173 : tested item173 4556108718144 := by
  constructor <;> decide +kernel

noncomputable def item175 : Nat → Nat := seed17% "c0175.dat"

theorem checked175 : tested item175 12601384995584 := by
  constructor <;> decide +kernel

noncomputable def item176 : Nat → Nat := seed17% "c0176.dat"

theorem checked176 : tested item176 2297925277184 := by
  constructor <;> decide +kernel

noncomputable def item178 : Nat → Nat := seed17% "c0178.dat"

theorem checked178 : tested item178 2251870315232 := by
  constructor <;> decide +kernel

noncomputable def item179 : Nat → Nat := seed17% "c0179.dat"

theorem checked179 : tested item179 7489504096256 := by
  constructor <;> decide +kernel

#print axioms checked179

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
