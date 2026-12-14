module

public import Level.Count.Comparison.Mid
public import Level.Count.Comparison.Late
public import Level.Count.Tree.Range
public import Level.Count.Selection.SelectRestrict
public import Level.Count.Selection.SelectScore

/-!
# From the score of a residue to visits for every representative

Only the first 2,400 trits enter the score. We transport the score to
the actual positive receiver before testing the ratio of its size to N.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

set_option exponentiation.threshold 2500
set_option maxRecDepth 6144

private theorem upper_mod_aux (a b t : ℕ) :
    (↑(t % 3 ^ (a + b) / 3 ^ a : ℕ) : ResidueGroup b) = ↑(t / 3 ^ a : ℕ) := by
  rw [pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_modEq _ _

theorem upper_mod (t : ℕ) : upperFine (t % 3 ^ 2400) = upperFine t :=
  upper_mod_aux 41 2359 t

private theorem low_mod_aux {a b : ℕ} (h : a ≤ b) (t : ℕ) :
    t % 3 ^ b % 3 ^ a = t % 3 ^ a :=
  Nat.mod_mod_of_dvd t (pow_dvd_pow 3 h)

/-- A single score test supplies both the middle and late visit estimates. -/
def BothForecasts : Prop :=
  ∀ {A : Finset BWord} {α : BWord → ℝ} {t : ℕ}, Seed A →
    (∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) → 1 ≤ t →
    t % 3 ^ 41 = 23967703934892055739 →
    5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine t) →
    Mid.Terminal A α t ∧ LateInput t (family A 246)

attribute [local irreducible] upperFine restrictNative fine

theorem offer_of_forecast (hf : BothForecasts) (A : Finset BWord) (α : BWord → ℝ) (x : ℕ)
    (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (_ : 1 ≤ x) (_ : x < 3 ^ 2400) (ha : x % 3 ^ 41 = 23967703934892055739)
    (hs : 5.765 ≤ nativeScore (restrictNative (fine A α)) (upperFine x)) : Offers x := by
  intro N t ht he hL
  subst x
  rw [upper_mod] at hs
  rw [low_mod_aux (by decide : 41 ≤ 2400)] at ha
  have ht' : 1 ≤ t := le_trans (by decide) ht
  obtain ⟨hm, hl⟩ := hf hA hα ht' ha hs
  rcases lt_or_ge (clockLevel N t) 149999998 with hu | hu
  · exact mid_visit ht' hL hu hA hα hm
  exact late_pack ht' hl hu

end CollatzLocal.Narrow
end
