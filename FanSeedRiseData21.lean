module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item190 : Nat → Nat := seed17% "c0190.dat"

theorem checked190 : tested item190 6695414340608 := by
  constructor <;> decide +kernel

noncomputable def item191 : Nat → Nat := seed17% "c0191.dat"

theorem checked191 : tested item191 3739016180992 := by
  constructor <;> decide +kernel

noncomputable def item193 : Nat → Nat := seed17% "c0193.dat"

theorem checked193 : tested item193 3849359925504 := by
  constructor <;> decide +kernel

noncomputable def item194 : Nat → Nat := seed17% "c0194.dat"

theorem checked194 : tested item194 2053898581632 := by
  constructor <;> decide +kernel

noncomputable def item196 : Nat → Nat := seed17% "c0196.dat"

theorem checked196 : tested item196 2759803714048 := by
  constructor <;> decide +kernel

noncomputable def item197 : Nat → Nat := seed17% "c0197.dat"

theorem checked197 : tested item197 3236089403456 := by
  constructor <;> decide +kernel

#print axioms checked197

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
