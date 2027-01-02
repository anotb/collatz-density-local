module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item73 : Nat → Nat := seed17% "c0073.dat"

theorem checked73 : tested item73 2105068552768 := by
  constructor <;> decide +kernel

noncomputable def item74 : Nat → Nat := seed17% "c0074.dat"

theorem checked74 : tested item74 5897000512128 := by
  constructor <;> decide +kernel

noncomputable def item76 : Nat → Nat := seed17% "c0076.dat"

theorem checked76 : tested item76 11979612329216 := by
  constructor <;> decide +kernel

noncomputable def item77 : Nat → Nat := seed17% "c0077.dat"

theorem checked77 : tested item77 1608617644160 := by
  constructor <;> decide +kernel

noncomputable def item79 : Nat → Nat := seed17% "c0079.dat"

theorem checked79 : tested item79 2073749714240 := by
  constructor <;> decide +kernel

noncomputable def item80 : Nat → Nat := seed17% "c0080.dat"

theorem checked80 : tested item80 8022440031744 := by
  constructor <;> decide +kernel

#print axioms checked80

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
