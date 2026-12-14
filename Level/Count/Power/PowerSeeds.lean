module

public import Level.Count.Power.PowerSeedSixteenth

/-!
# Primitive estimates through depth sixteen

The centering discount is strongest when the positive representative
is divisible by two or four and is not divisible by eight.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Seed
open CollatzPosDens Five.Marked

theorem rates {d : ℕ} (h : 0 < d) (hd : d ≤ 16) : Rates d := by
  rcases show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 by omega with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rates1
  · exact rates2
  · exact rates3
  · exact rates4
  · exact rates5
  · exact rates6
  · exact rates7
  · exact rates8
  · exact rates9
  · exact rates10
  · exact rates11
  · exact rates12
  · exact rates13
  · exact rates14
  · exact rates15
  · exact rates16

theorem small (d : ℕ) (hd : d ≤ 16) : PowerAt d (mixedWeight d) := by
  rcases Nat.eq_zero_or_pos d with rfl | h
  · intro y _
    rw [← dft_one,dft,core_zero,seed_eq hd]
    norm_num [localSeed]
  exact (rates h hd).power h hd

theorem centered {d : ℕ} (h : 0 < d) (hd : d ≤ 16)
    (y : ResidueGroup d) (hy : IsUnit y) :
    ‖refLawDft d y‖ * mixedWeight d ≤ (budget d (center (3 ^ d) y.val) : ℝ) / 1000 :=
  (rates h hd).centered h hd y hy

end CollatzLocal.Narrow.Seed
end
