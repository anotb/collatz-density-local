module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item1 : Nat → Nat := seed17% "c0001.dat"

theorem checked1 : tested item1 4250898293504 := by
  constructor <;> decide +kernel

noncomputable def item2 : Nat → Nat := seed17% "c0002.dat"

theorem checked2 : tested item2 6301047147776 := by
  constructor <;> decide +kernel

noncomputable def item4 : Nat → Nat := seed17% "c0004.dat"

theorem checked4 : tested item4 4920329676480 := by
  constructor <;> decide +kernel

noncomputable def item5 : Nat → Nat := seed17% "c0005.dat"

theorem checked5 : tested item5 3849377339328 := by
  constructor <;> decide +kernel

noncomputable def item7 : Nat → Nat := seed17% "c0007.dat"

theorem checked7 : tested item7 2405577563520 := by
  constructor <;> decide +kernel

noncomputable def item8 : Nat → Nat := seed17% "c0008.dat"

theorem checked8 : tested item8 6304293072384 := by
  constructor <;> decide +kernel

#print axioms checked8

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
