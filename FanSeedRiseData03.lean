module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item28 : Nat → Nat := seed17% "c0028.dat"

theorem checked28 : tested item28 4683684865152 := by
  constructor <;> decide +kernel

noncomputable def item29 : Nat → Nat := seed17% "c0029.dat"

theorem checked29 : tested item29 4671763136320 := by
  constructor <;> decide +kernel

noncomputable def item31 : Nat → Nat := seed17% "c0031.dat"

theorem checked31 : tested item31 4217438644864 := by
  constructor <;> decide +kernel

noncomputable def item32 : Nat → Nat := seed17% "c0032.dat"

theorem checked32 : tested item32 1965634121920 := by
  constructor <;> decide +kernel

noncomputable def item34 : Nat → Nat := seed17% "c0034.dat"

theorem checked34 : tested item34 4038417164608 := by
  constructor <;> decide +kernel

noncomputable def item35 : Nat → Nat := seed17% "c0035.dat"

theorem checked35 : tested item35 2108555532096 := by
  constructor <;> decide +kernel

#print axioms checked35

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
