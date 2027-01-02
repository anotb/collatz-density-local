module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item181 : Nat → Nat := seed17% "c0181.dat"

theorem checked181 : tested item181 2764852675392 := by
  constructor <;> decide +kernel

noncomputable def item182 : Nat → Nat := seed17% "c0182.dat"

theorem checked182 : tested item182 20967772169472 := by
  constructor <;> decide +kernel

noncomputable def item184 : Nat → Nat := seed17% "c0184.dat"

theorem checked184 : tested item184 6369726227200 := by
  constructor <;> decide +kernel

noncomputable def item185 : Nat → Nat := seed17% "c0185.dat"

theorem checked185 : tested item185 1245890406848 := by
  constructor <;> decide +kernel

noncomputable def item187 : Nat → Nat := seed17% "c0187.dat"

theorem checked187 : tested item187 4708904038912 := by
  constructor <;> decide +kernel

noncomputable def item188 : Nat → Nat := seed17% "c0188.dat"

theorem checked188 : tested item188 13404982319104 := by
  constructor <;> decide +kernel

#print axioms checked188

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
