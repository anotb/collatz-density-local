module

public import Level.Count.Word.Value

/-! The numerator of a concatenation of two inverse words. -/

@[expose] public section
namespace CollatzLocal.Fold.Joined
open Finset CollatzPosDens.Level.FixedTime

theorem append_value (u v : BWord) :
    numerator (u ++ v) = 2 ^ v.length * numerator u + 3 ^ ones u * numerator v := by
  induction u with
  | nil => simp [numerator, ones]
  | cons b u ih =>
    cases b
    · simpa only [List.cons_append,numerator,ones,List.count_cons_of_ne
        (by decide : false ≠ true)] using ih
    · simp [numerator, ih, ones, pow_add, pow_succ]
      ring

end CollatzLocal.Fold.Joined
end
