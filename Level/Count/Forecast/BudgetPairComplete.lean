module

public import Level.Count.Forecast.BudgetPairUpper

/-!
# A consecutive correction interval for the 26-letter block

Each word packs fourteen positions in 84 bits. The least significant
six-bit field gives the largest position.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Pair

set_option linter.style.longLine false
set_option maxRecDepth 8192

open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

theorem pair_interval : Interval 3670965 12669828 :=
  (((((segment0.join (segment1.join segment2)).join (segment3.join (segment4.join segment5))).join ((segment6.join (segment7.join segment8)).join (segment9.join (segment10.join segment11)))).join (((segment12.join (segment13.join segment14)).join (segment15.join (segment16.join segment17))).join ((segment18.join (segment19.join segment20)).join (segment21.join (segment22.join segment23))))).join ((((segment24.join (segment25.join segment26)).join (segment27.join (segment28.join segment29))).join ((segment30.join (segment31.join segment32)).join (segment33.join (segment34.join segment35)))).join (((segment36.join (segment37.join segment38)).join (segment39.join (segment40.join segment41))).join ((segment42.join (segment43.join segment44)).join ((segment45.join segment46).join (segment47.join segment48))))))

theorem pair_words (n : ℕ) (hl : 3670965 ≤ n) (hu : n < 3670965 + 12669828) :
    ∃ a b : BWord, a.length = 48 ∧ b.length = 48 ∧ ones a = 14 ∧ ones b = 14 ∧
      (∃ u, numerator a = 1 + 3 ^ 15 * u) ∧
      (∃ v, numerator b = 105341 + 3 ^ 15 * v) ∧
      numerator a + numerator b = 105342 + 3 ^ 15 * n :=
  (pair_interval n hl hu).words

end CollatzLocal.Narrow.Pair

namespace CollatzLocal.Narrow
open CollatzPosDens.Level.FixedTime CollatzLocal.Fold

theorem correction26 (full : Header.Full 241 12 27) (z : ℕ) (hz : ¬3 ∣ z) :
    ∃ H : ℕ, ∀ t ≤ 12669827, ∃ u v : BWord,
      u.length = 192 + 289 ∧ v.length = 192 + 289 ∧ ones u = 26 ∧ ones v = 26 ∧
      numerator u + 2 ^ 192 * 3 ^ 26 * 1 ≡ 2 ^ (192+289) * z [MOD 3 ^ 27] ∧
      numerator v + 2 ^ 192 * 3 ^ 26 * 1 ≡ 2 ^ (192+289) * z [MOD 3 ^ 27] ∧
      numerator u + numerator v = H + 2 ^ 192 * 3 ^ 27 * t :=
  Pair.correction_of_interval Pair.pair_interval full z hz

end CollatzLocal.Narrow
end
