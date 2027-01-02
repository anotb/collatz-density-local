module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item109 : Nat → Nat := seed17% "c0109.dat"

theorem checked109 : tested item109 3789267960576 := by
  constructor <;> decide +kernel

noncomputable def item110 : Nat → Nat := seed17% "c0110.dat"

theorem checked110 : tested item110 3988519168256 := by
  constructor <;> decide +kernel

noncomputable def item112 : Nat → Nat := seed17% "c0112.dat"

theorem checked112 : tested item112 5275131534976 := by
  constructor <;> decide +kernel

noncomputable def item113 : Nat → Nat := seed17% "c0113.dat"

theorem checked113 : tested item113 2516352233664 := by
  constructor <;> decide +kernel

noncomputable def item115 : Nat → Nat := seed17% "c0115.dat"

theorem checked115 : tested item115 2441140261568 := by
  constructor <;> decide +kernel

noncomputable def item116 : Nat → Nat := seed17% "c0116.dat"

theorem checked116 : tested item116 2433828994944 := by
  constructor <;> decide +kernel

#print axioms checked116

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
