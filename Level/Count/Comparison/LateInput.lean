module

public import Level.Five.Family
public import Level.FixedTime.Terminal

/-! # Forecast at the last finite generation -/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

/-- At an arbitrary fixed number of additional odd departures, all
continuations are counted in the upper estimate. -/
noncomputable def lateRaw (t k : ℕ) (u : BWord) : ℝ :=
  rawTerm t u * refDensity k ((bsrc u t).num : ResidueGroup k)

noncomputable def lateCentral (T : ℕ) : Finset BWord :=
  (wordsUpTo (2 * 249848476 + 170000)).filter fun v =>
    ones v = 38539885 ∧ v.getLast? = some true ∧
    2 * 249848476 ≤ T + v.length + 70380 ∧ T + v.length ≤ 2 * 249848476 + 170000

/-- This input contains only data at the four finite dates. -/
structure LateInput (t : ℕ) (W : Finset BWord) : Prop where
  shape : ∀ u ∈ W, ones u = 211308591 ∧ u.getLast? = some true ∧
    2 * 211308591 ≤ u.length + 1172892 ∧ u.length ≤ 2 * 211308591 + 1172892 ∧
    59 / 64 ≤ (boff u : ℝ) ∧ (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 78
  upper : ∀ k ∈ ({0, 11798941, 26258555, 38539885} : Finset ℕ),
    3 * 2 ^ 65 * ∑ u ∈ W, lateRaw t k u ≤ 100
  central : 0.004 ≤ 3 * 2 ^ 65 * ∑ u ∈ W, ∑ v ∈ lateCentral u.length, rawTerm t (u ++ v)

end CollatzLocal.Narrow
end
