module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item64 : Nat → Nat := seed17% "c0064.dat"

theorem checked64 : tested item64 3844261930368 := by
  constructor <;> decide +kernel

noncomputable def item65 : Nat → Nat := seed17% "c0065.dat"

theorem checked65 : tested item65 4765744732480 := by
  constructor <;> decide +kernel

noncomputable def item67 : Nat → Nat := seed17% "c0067.dat"

theorem checked67 : tested item67 6086900405632 := by
  constructor <;> decide +kernel

noncomputable def item68 : Nat → Nat := seed17% "c0068.dat"

theorem checked68 : tested item68 2800549258304 := by
  constructor <;> decide +kernel

noncomputable def item70 : Nat → Nat := seed17% "c0070.dat"

theorem checked70 : tested item70 2785789172800 := by
  constructor <;> decide +kernel

noncomputable def item71 : Nat → Nat := seed17% "c0071.dat"

theorem checked71 : tested item71 10176436515072 := by
  constructor <;> decide +kernel

#print axioms checked71

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
