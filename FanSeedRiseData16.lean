module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item145 : Nat → Nat := seed17% "c0145.dat"

theorem checked145 : tested item145 4375218691968 := by
  constructor <;> decide +kernel

noncomputable def item146 : Nat → Nat := seed17% "c0146.dat"

theorem checked146 : tested item146 3221441543936 := by
  constructor <;> decide +kernel

noncomputable def item148 : Nat → Nat := seed17% "c0148.dat"

theorem checked148 : tested item148 7808641565568 := by
  constructor <;> decide +kernel

noncomputable def item149 : Nat → Nat := seed17% "c0149.dat"

theorem checked149 : tested item149 2037706376800 := by
  constructor <;> decide +kernel

noncomputable def item151 : Nat → Nat := seed17% "c0151.dat"

theorem checked151 : tested item151 3107497346304 := by
  constructor <;> decide +kernel

noncomputable def item152 : Nat → Nat := seed17% "c0152.dat"

theorem checked152 : tested item152 21056393281280 := by
  constructor <;> decide +kernel

#print axioms checked152

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
