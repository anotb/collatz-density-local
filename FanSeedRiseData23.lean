module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item208 : Nat → Nat := seed17% "c0208.dat"

theorem checked208 : tested item208 2743849834560 := by
  constructor <;> decide +kernel

noncomputable def item209 : Nat → Nat := seed17% "c0209.dat"

theorem checked209 : tested item209 8125345138560 := by
  constructor <;> decide +kernel

noncomputable def item211 : Nat → Nat := seed17% "c0211.dat"

theorem checked211 : tested item211 4511973346880 := by
  constructor <;> decide +kernel

noncomputable def item212 : Nat → Nat := seed17% "c0212.dat"

theorem checked212 : tested item212 1829743234112 := by
  constructor <;> decide +kernel

noncomputable def item214 : Nat → Nat := seed17% "c0214.dat"

theorem checked214 : tested item214 2221700479680 := by
  constructor <;> decide +kernel

noncomputable def item215 : Nat → Nat := seed17% "c0215.dat"

theorem checked215 : tested item215 5701701731712 := by
  constructor <;> decide +kernel

#print axioms checked215

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
