module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item91 : Nat → Nat := seed17% "c0091.dat"

theorem checked91 : tested item91 11461568889600 := by
  constructor <;> decide +kernel

noncomputable def item92 : Nat → Nat := seed17% "c0092.dat"

theorem checked92 : tested item92 3949681761536 := by
  constructor <;> decide +kernel

noncomputable def item94 : Nat → Nat := seed17% "c0094.dat"

theorem checked94 : tested item94 8920951996928 := by
  constructor <;> decide +kernel

noncomputable def item95 : Nat → Nat := seed17% "c0095.dat"

theorem checked95 : tested item95 3707503395264 := by
  constructor <;> decide +kernel

noncomputable def item97 : Nat → Nat := seed17% "c0097.dat"

theorem checked97 : tested item97 1822497364192 := by
  constructor <;> decide +kernel

noncomputable def item98 : Nat → Nat := seed17% "c0098.dat"

theorem checked98 : tested item98 5917218688000 := by
  constructor <;> decide +kernel

#print axioms checked98

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
