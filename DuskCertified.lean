module
public import Level.Five.GateNarrowHeaderBase

/-! Header lifts with a removable tail and a packed duration sum. -/
@[expose] public section
namespace CollatzLocal.Fold.Header.Dusk
open CollatzPosDens.Level.FixedTime

/-- Each position p i records the exact number of zeros removed from the
right of the representative for i. The sum packs groups of four positions
in digits of radix 2^112. -/
def Certified (D r k h z H : ℕ) : Prop :=
  ∃ p : ℕ → ℕ,
    (∀ i < 3^h, ∃ u : BWord, ones u = r ∧ u.length + p i = D ∧
      2^(p i) * numerator u ≡ z + 3^k * i [MOD 3^(k+h)]) ∧
    (∑ i ∈ Finset.range (3^h), (2:ℕ)^(112*(p i / 4))) = H

#print axioms Certified
end CollatzLocal.Fold.Header.Dusk
end
