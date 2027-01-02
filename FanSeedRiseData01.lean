module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item10 : Nat → Nat := seed17% "c0010.dat"

theorem checked10 : tested item10 7663100174080 := by
  constructor <;> decide +kernel

noncomputable def item11 : Nat → Nat := seed17% "c0011.dat"

theorem checked11 : tested item11 3614391686528 := by
  constructor <;> decide +kernel

noncomputable def item13 : Nat → Nat := seed17% "c0013.dat"

theorem checked13 : tested item13 5948265031424 := by
  constructor <;> decide +kernel

noncomputable def item14 : Nat → Nat := seed17% "c0014.dat"

theorem checked14 : tested item14 2608797526208 := by
  constructor <;> decide +kernel

noncomputable def item16 : Nat → Nat := seed17% "c0016.dat"

theorem checked16 : tested item16 2191420827904 := by
  constructor <;> decide +kernel

noncomputable def item17 : Nat → Nat := seed17% "c0017.dat"

theorem checked17 : tested item17 6063221103616 := by
  constructor <;> decide +kernel

#print axioms checked17

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
