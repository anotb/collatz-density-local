module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item163 : Nat → Nat := seed17% "c0163.dat"

theorem checked163 : tested item163 3817744465472 := by
  constructor <;> decide +kernel

noncomputable def item164 : Nat → Nat := seed17% "c0164.dat"

theorem checked164 : tested item164 7590952627968 := by
  constructor <;> decide +kernel

noncomputable def item166 : Nat → Nat := seed17% "c0166.dat"

theorem checked166 : tested item166 4258079965440 := by
  constructor <;> decide +kernel

noncomputable def item167 : Nat → Nat := seed17% "c0167.dat"

theorem checked167 : tested item167 6101002804480 := by
  constructor <;> decide +kernel

noncomputable def item169 : Nat → Nat := seed17% "c0169.dat"

theorem checked169 : tested item169 2748216907456 := by
  constructor <;> decide +kernel

noncomputable def item170 : Nat → Nat := seed17% "c0170.dat"

theorem checked170 : tested item170 3326996606208 := by
  constructor <;> decide +kernel

#print axioms checked170

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
