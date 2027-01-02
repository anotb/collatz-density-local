module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item118 : Nat → Nat := seed17% "c0118.dat"

theorem checked118 : tested item118 7020167919232 := by
  constructor <;> decide +kernel

noncomputable def item119 : Nat → Nat := seed17% "c0119.dat"

theorem checked119 : tested item119 4629146543808 := by
  constructor <;> decide +kernel

noncomputable def item121 : Nat → Nat := seed17% "c0121.dat"

theorem checked121 : tested item121 20758253838848 := by
  constructor <;> decide +kernel

noncomputable def item122 : Nat → Nat := seed17% "c0122.dat"

theorem checked122 : tested item122 2130838932416 := by
  constructor <;> decide +kernel

noncomputable def item124 : Nat → Nat := seed17% "c0124.dat"

theorem checked124 : tested item124 2903687703488 := by
  constructor <;> decide +kernel

noncomputable def item125 : Nat → Nat := seed17% "c0125.dat"

theorem checked125 : tested item125 8940307887232 := by
  constructor <;> decide +kernel

#print axioms checked125

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
