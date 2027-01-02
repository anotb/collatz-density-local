module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item199 : Nat → Nat := seed17% "c0199.dat"

theorem checked199 : tested item199 5368644552832 := by
  constructor <;> decide +kernel

noncomputable def item200 : Nat → Nat := seed17% "c0200.dat"

theorem checked200 : tested item200 3745754363072 := by
  constructor <;> decide +kernel

noncomputable def item202 : Nat → Nat := seed17% "c0202.dat"

theorem checked202 : tested item202 13123321056000 := by
  constructor <;> decide +kernel

noncomputable def item203 : Nat → Nat := seed17% "c0203.dat"

theorem checked203 : tested item203 1801832927200 := by
  constructor <;> decide +kernel

noncomputable def item205 : Nat → Nat := seed17% "c0205.dat"

theorem checked205 : tested item205 4117186034688 := by
  constructor <;> decide +kernel

noncomputable def item206 : Nat → Nat := seed17% "c0206.dat"

theorem checked206 : tested item206 13054337463040 := by
  constructor <;> decide +kernel

#print axioms checked206

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
