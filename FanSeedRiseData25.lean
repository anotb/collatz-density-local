module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item226 : Nat → Nat := seed17% "c0226.dat"

theorem checked226 : tested item226 4645909568704 := by
  constructor <;> decide +kernel

noncomputable def item227 : Nat → Nat := seed17% "c0227.dat"

theorem checked227 : tested item227 4095294374528 := by
  constructor <;> decide +kernel

noncomputable def item229 : Nat → Nat := seed17% "c0229.dat"

theorem checked229 : tested item229 6635793258112 := by
  constructor <;> decide +kernel

noncomputable def item230 : Nat → Nat := seed17% "c0230.dat"

theorem checked230 : tested item230 1711457238016 := by
  constructor <;> decide +kernel

noncomputable def item232 : Nat → Nat := seed17% "c0232.dat"

theorem checked232 : tested item232 2316000237376 := by
  constructor <;> decide +kernel

noncomputable def item233 : Nat → Nat := seed17% "c0233.dat"

theorem checked233 : tested item233 13140210658944 := by
  constructor <;> decide +kernel

#print axioms checked233

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
