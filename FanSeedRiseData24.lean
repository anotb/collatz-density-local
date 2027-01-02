module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item217 : Nat → Nat := seed17% "c0217.dat"

theorem checked217 : tested item217 2337325263168 := by
  constructor <;> decide +kernel

noncomputable def item218 : Nat → Nat := seed17% "c0218.dat"

theorem checked218 : tested item218 7000381638656 := by
  constructor <;> decide +kernel

noncomputable def item220 : Nat → Nat := seed17% "c0220.dat"

theorem checked220 : tested item220 7394303618560 := by
  constructor <;> decide +kernel

noncomputable def item221 : Nat → Nat := seed17% "c0221.dat"

theorem checked221 : tested item221 2711632383936 := by
  constructor <;> decide +kernel

noncomputable def item223 : Nat → Nat := seed17% "c0223.dat"

theorem checked223 : tested item223 2695377651712 := by
  constructor <;> decide +kernel

noncomputable def item224 : Nat → Nat := seed17% "c0224.dat"

theorem checked224 : tested item224 3475231821440 := by
  constructor <;> decide +kernel

#print axioms checked224

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
