module

public import Level.Count.Shift.ShiftSparseA
public import Level.Count.Shift.ShiftSparseB
import Mathlib.Tactic.IntervalCases

/-! Fixed residue classes for the two capacities of the upper 26-letter rows. -/

@[expose] public section
namespace CollatzLocal.Narrow.High
open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

theorem high7 {k x : ℕ} (hk : k ≤ 7) (hx : x ≡ 1414 [MOD 3 ^ 7]) :
    ∃ w : BWord, w.length = 47 ∧ ones w = 14 - k ∧
      numerator w ≡ x [MOD 3 ^ 15] ∧ numerator w ≤ 5236628 * 3 ^ 15 := by
  have hb : Block k 5236628 (3 ^ 7) 1414 0 (3 ^ 8) := by
    interval_cases k
    · exact row70
    · exact row71
    · exact row72
    · exact row73
    · exact row74
    · exact row75
    · exact row76
    · exact row77
  exact Block.cover (p := 7) (r := 8) hb (by decide) (by decide) hx

theorem high6 {k x : ℕ} (hk : k ≤ 6) (hx : x ≡ 1016 [MOD 3 ^ 8]) :
    ∃ w : BWord, w.length = 47 ∧ ones w = 14 - k ∧
      numerator w ≡ x [MOD 3 ^ 15] ∧ numerator w ≤ 11195 * 3 ^ 15 := by
  have hb : Block k 11195 (3 ^ 8) 1016 0 (3 ^ 7) := by
    interval_cases k
    · exact row60
    · exact row61
    · exact row62
    · exact row63
    · exact row64
    · exact row65
    · exact row66
  exact Block.cover (p := 8) (r := 7) hb (by decide) (by decide) hx

end CollatzLocal.Narrow.High
end
