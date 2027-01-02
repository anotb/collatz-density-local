module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item37 : Nat → Nat := seed17% "c0037.dat"

theorem checked37 : tested item37 3579727941568 := by
  constructor <;> decide +kernel

noncomputable def item38 : Nat → Nat := seed17% "c0038.dat"

theorem checked38 : tested item38 7008429107200 := by
  constructor <;> decide +kernel

noncomputable def item40 : Nat → Nat := seed17% "c0040.dat"

theorem checked40 : tested item40 9942669070976 := by
  constructor <;> decide +kernel

noncomputable def item41 : Nat → Nat := seed17% "c0041.dat"

theorem checked41 : tested item41 2966392959552 := by
  constructor <;> decide +kernel

noncomputable def item43 : Nat → Nat := seed17% "c0043.dat"

theorem checked43 : tested item43 2691487529472 := by
  constructor <;> decide +kernel

noncomputable def item44 : Nat → Nat := seed17% "c0044.dat"

theorem checked44 : tested item44 6091944923008 := by
  constructor <;> decide +kernel

#print axioms checked44

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
