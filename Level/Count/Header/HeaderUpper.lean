module

public import Level.Count.Header.HeaderUpperBase
public import Level.Count.Shift.ShiftSparse

/-! The fixed translation and the completed upper row in the 26-mark comparison. -/

@[expose] public section
namespace CollatzLocal.Fold.Header
open CollatzPosDens.Level.FixedTime CollatzLocal.Narrow

theorem upper26 (full : Full 241 12 27) (v m x y : ℕ) (hv : v = 7 ∨ v = 6) (hx : ¬3 ∣ x) :
    ∃ H₀ : ℕ, 2 ^ (m + 192) ∣ H₀ ∧
      H₀ + 3 ^ 26 * y ≡ 2 ^ (m + 192 + 289) * x [MOD 3 ^ 27] ∧
      ∀ w : BWord, w.length = 192 → ones w ≤ v → ∃ u : BWord,
        u.length = 481 ∧ ones u = 26 ∧
        2 ^ m * numerator u + 3 ^ 26 * y ≡ 2 ^ (m + 192 + 289) * x [MOD 3 ^ 27] ∧
        numerator u ≡ 3 ^ (26 - ones w) * numerator w [MOD 2 ^ 192] ∧
        H₀ ≤ 2 ^ m * numerator u + 2 ^ (m + 192) * 3 ^ 27 ∧
        2 ^ m * numerator u ≤ H₀ + 2 ^ (m + 192) * 3 ^ 27 * (if v = 7 then 5236629 else 11196) :=
  upper26_of_fits (fun {k z} hk he => High.high7 (k := k) (x := z) hk he)
    (fun {k z} hk he => High.high6 (k := k) (x := z) hk he)
    full v m x y hv hx

end CollatzLocal.Fold.Header
end
