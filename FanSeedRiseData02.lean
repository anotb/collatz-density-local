module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item19 : Nat → Nat := seed17% "c0019.dat"

theorem checked19 : tested item19 4052777359744 := by
  constructor <;> decide +kernel

noncomputable def item20 : Nat → Nat := seed17% "c0020.dat"

theorem checked20 : tested item20 13333917912576 := by
  constructor <;> decide +kernel

noncomputable def item22 : Nat → Nat := seed17% "c0022.dat"

theorem checked22 : tested item22 4297986291392 := by
  constructor <;> decide +kernel

noncomputable def item23 : Nat → Nat := seed17% "c0023.dat"

theorem checked23 : tested item23 1287282786304 := by
  constructor <;> decide +kernel

noncomputable def item25 : Nat → Nat := seed17% "c0025.dat"

theorem checked25 : tested item25 3304212008000 := by
  constructor <;> decide +kernel

noncomputable def item26 : Nat → Nat := seed17% "c0026.dat"

theorem checked26 : tested item26 9384355041536 := by
  constructor <;> decide +kernel

#print axioms checked26

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
