module

public import Level.Count.Power.PowerProfile
public import Level.Count.Arc.ArcPrice

/-!
# The pointwise lower envelope for the reciprocal transform bounds

Each early comparison is held constant after its own cutoff. Taking
the larger denominator is legitimate at every individual conductor.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open CollatzPosDens

def earlyNum (a b stop s : ℕ) : ℕ :=
  localSeed s * a ^ min (s - 16) 69 * b ^ (min s stop - 85)

def earlyDen (stop s : ℕ) : ℕ := 1000 * 10000 ^ (min s stop - 16)

noncomputable def earlyWeight (a b stop s : ℕ) : ℝ :=
  (earlyNum a b stop s : ℝ) / earlyDen stop s

noncomputable def mixedWeight (s : ℕ) : ℝ :=
  max (unmarkedWeight s) (max (earlyWeight 10840 10450 122 s)
    (max (earlyWeight 10815 10400 145 s) (earlyWeight 10790 10320 190 s)))

def MixedProfile : Prop :=
  ∀ s : ℕ, ∀ x : ResidueGroup s, IsUnit x → ‖refLawDft s x‖ ≤ 1 / mixedWeight s

theorem mixedWeight_pos (s : ℕ) : 0 < mixedWeight s :=
  lt_of_lt_of_le (unmarkedWeight_pos s) (le_max_left _ _)

theorem MixedProfile.primitive (h : MixedProfile) : PrimitiveProfile :=
  fun s x hx => (h s x hx).trans
    (one_div_le_one_div_of_le (unmarkedWeight_pos _) (le_max_left _ _))

theorem MixedProfile.squared (h : MixedProfile) (s : ℕ) (x : ResidueGroup s) (hx : IsUnit x) :
    ‖refLawDft s x‖ ^ 2 ≤ 1 / mixedWeight s ^ 2 := by
  simpa only [div_pow,one_pow] using pow_le_pow_left₀ (norm_nonneg _) (h s x hx) 2

theorem unmarkedWeight_boundary :
    2514974.5 ≤ unmarkedWeight 435 ∧ unmarkedWeight 435 ≤ 2514975 := by
  rw [unmarkedWeight_early le_rfl, le_div_iff₀ (Nat.cast_pos.mpr (unmarkedDen_pos _)),
    div_le_iff₀ (Nat.cast_pos.mpr (unmarkedDen_pos _))]
  have h : (5029949 : ℝ) * unmarkedDen 435 ≤ 2 * unmarkedNum 435 := by
    exact_mod_cast (show 5029949 * unmarkedDen 435 ≤ 2 * unmarkedNum 435 by decide +kernel)
  constructor
  · linarith only [h]
  exact_mod_cast (show unmarkedNum 435 ≤ 2514975 * unmarkedDen 435 by decide +kernel)

theorem unmarkedWeight_fifths {s : ℕ} (hs : 435 ≤ s) :
    2.46 / (s : ℝ) ^ 5 ≤ 1 / unmarkedWeight s ^ 2 ∧
      1 / unmarkedWeight s ^ 2 ≤ 2.462517 / (s : ℝ) ^ 5 := by
  have h₀ : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hl := pow_le_pow_left₀ (by norm_num) unmarkedWeight_boundary.1 2
  have hu := pow_le_pow_left₀ (unmarkedWeight_pos 435).le unmarkedWeight_boundary.2 2
  rw [div_le_div_iff₀ (by positivity) (pow_pos (unmarkedWeight_pos _) 2),
    div_le_div_iff₀ (pow_pos (unmarkedWeight_pos _) 2) (by positivity),
    unmarkedWeight_late hs, one_mul]
  have hl' : (1 : ℝ) ≤ 2.462517 * (unmarkedWeight 435 ^ 2 / 435 ^ 5) := by
    linarith only [hl]
  have hu' : (2.46 : ℝ) * (unmarkedWeight 435 ^ 2 / 435 ^ 5) ≤ 1 := by
    linarith only [hu]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hu' (pow_pos h₀ 5).le]
  · linarith only [mul_le_mul_of_nonneg_right hl' (pow_pos h₀ 5).le]

end CollatzLocal.Narrow
end
