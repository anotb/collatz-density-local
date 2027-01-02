module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item127 : Nat → Nat := seed17% "c0127.dat"

theorem checked127 : tested item127 2149673282624 := by
  constructor <;> decide +kernel

noncomputable def item128 : Nat → Nat := seed17% "c0128.dat"

theorem checked128 : tested item128 6208259681536 := by
  constructor <;> decide +kernel

noncomputable def item130 : Nat → Nat := seed17% "c0130.dat"

theorem checked130 : tested item130 3616945779840 := by
  constructor <;> decide +kernel

noncomputable def item131 : Nat → Nat := seed17% "c0131.dat"

theorem checked131 : tested item131 2403084334592 := by
  constructor <;> decide +kernel

noncomputable def item133 : Nat → Nat := seed17% "c0133.dat"

theorem checked133 : tested item133 2392353927872 := by
  constructor <;> decide +kernel

noncomputable def item134 : Nat → Nat := seed17% "c0134.dat"

theorem checked134 : tested item134 6891073072896 := by
  constructor <;> decide +kernel

#print axioms checked134

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
