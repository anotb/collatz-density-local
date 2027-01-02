module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item82 : Nat → Nat := seed17% "c0082.dat"

theorem checked82 : tested item82 4625139928512 := by
  constructor <;> decide +kernel

noncomputable def item83 : Nat → Nat := seed17% "c0083.dat"

theorem checked83 : tested item83 4555704425984 := by
  constructor <;> decide +kernel

noncomputable def item85 : Nat → Nat := seed17% "c0085.dat"

theorem checked85 : tested item85 3285298271104 := by
  constructor <;> decide +kernel

noncomputable def item86 : Nat → Nat := seed17% "c0086.dat"

theorem checked86 : tested item86 3025016100608 := by
  constructor <;> decide +kernel

noncomputable def item88 : Nat → Nat := seed17% "c0088.dat"

theorem checked88 : tested item88 2002438540288 := by
  constructor <;> decide +kernel

noncomputable def item89 : Nat → Nat := seed17% "c0089.dat"

theorem checked89 : tested item89 4284595651968 := by
  constructor <;> decide +kernel

#print axioms checked89

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
