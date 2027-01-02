module
public import FanSeedRiseBook
meta import FanSeedRiseRead

public section
namespace CollatzLocal.Frugal.Rise.Gain.Books.Archive
set_option maxHeartbeats 190000000
set_option maxRecDepth 45000
set_option exponentiation.threshold 16000000

noncomputable def item154 : Nat → Nat := seed17% "c0154.dat"

theorem checked154 : tested item154 3096634390080 := by
  constructor <;> decide +kernel

noncomputable def item155 : Nat → Nat := seed17% "c0155.dat"

theorem checked155 : tested item155 8915186968064 := by
  constructor <;> decide +kernel

noncomputable def item157 : Nat → Nat := seed17% "c0157.dat"

theorem checked157 : tested item157 6531000956288 := by
  constructor <;> decide +kernel

noncomputable def item158 : Nat → Nat := seed17% "c0158.dat"

theorem checked158 : tested item158 1423027625280 := by
  constructor <;> decide +kernel

noncomputable def item160 : Nat → Nat := seed17% "c0160.dat"

theorem checked160 : tested item160 3150927679616 := by
  constructor <;> decide +kernel

noncomputable def item161 : Nat → Nat := seed17% "c0161.dat"

theorem checked161 : tested item161 20874733479168 := by
  constructor <;> decide +kernel

#print axioms checked161

end CollatzLocal.Frugal.Rise.Gain.Books.Archive
end
