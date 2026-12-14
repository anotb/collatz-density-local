module

public import Level.Count.Selection.SelectFinish
public import Level.Count.Comparison.ActivePair

/-!
# Passing the selected receivers to the active forecast

One prepared family and one common initial weight work for the whole
set of fine receivers. The forecast may choose its later tests after
the fine receiver is known.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

set_option exponentiation.threshold 2500
set_option maxRecDepth 6144
attribute [local irreducible] nativeInitial frameWords frameWeight

def HighFine (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) : Prop :=
  1 ≤ t ∧ t % 3 ^ 41 = 23967703934892055739 ∧
    5.765 ≤ nativeScore (restrictNative (Active.fine A α)) (upperFine t)

def ForecastGoal (Good : ℕ → Prop) : Prop :=
  ∀ (A : Finset BWord) (α : BWord → ℝ) (t : ℕ), Active.Seed A →
    (∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) → 1 ≤ t → t < 3 ^ 2400 →
    t % 3 ^ 41 = 23967703934892055739 →
    5.765 ≤ nativeScore (restrictNative (Active.fine A α)) (upperFine t) → Good t

theorem select600_family
    (hn : ∃ P : Finset BWord, NativePrep P ∧ 8.2 ≤ nativeScale * bmass (nativeInitial P))
    (hr : ResidualRates600) :
    ∃ (A : Finset BWord) (α : BWord → ℝ), Active.Seed A ∧
      (∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1) ∧
      ∃ C F : Finset ℕ, 138 * 3 ^ 559 ≤ 10000 * C.card ∧
        (∀ y ∈ C, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) ∧
        (∀ y ∈ C, 512 * #{v ∈ range (3 ^ 1800) | y + 3 ^ 600 * v ∉ F} ≤ 3 ^ 1800) ∧
        (∀ t ∈ F, t < 3 ^ 2400 ∧ HighFine A α t) := by
  obtain ⟨P,hp,hm⟩ := hn
  let A := frameWords P 4223
  let α : BWord → ℝ := fun _ => frameWeight P
  have hA : Active.Seed A := fun u hu => frameWords_final (w := u) hp hu
  have hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1 :=
    fun _ _ => ⟨(frameWeight_bounds hm).1, (frameWeight_bounds hm).2.1⟩
  have hc : ∀ x, proj 2003 (frameLaw P (frameWeight P) 4223) x ≤ 0.376 * 136 :=
    Active.native_cap (A := A) (α := α) hA hα
  refine ⟨A, α, hA, hα, select600_of_rates (Good := HighFine A α) hp hm hc hr ?_⟩
  intro t _ ha hs
  have ht : 1 ≤ t % 3 ^ 41 := by rw [ha]; decide
  exact ⟨ht.trans (Nat.mod_le ..), ha, hs⟩

theorem select600_apply {Good : ℕ → Prop}
    (hn : ∃ P : Finset BWord, NativePrep P ∧ 8.2 ≤ nativeScale * bmass (nativeInitial P))
    (hr : ResidualRates600) (hgood : ForecastGoal Good) :
    ∃ C F : Finset ℕ, 138 * 3 ^ 559 ≤ 10000 * C.card ∧
      (∀ y ∈ C, y < 3 ^ 600 ∧ y % 3 ^ 41 = 23967703934892055739) ∧
      (∀ y ∈ C, 512 * #{v ∈ range (3 ^ 1800) | y + 3 ^ 600 * v ∉ F} ≤ 3 ^ 1800) ∧
      (∀ t ∈ F, t < 3 ^ 2400 ∧ Good t) := by
  obtain ⟨A,α,hA,hα,C,F,hc,hy,hv,hf⟩ := select600_family hn hr
  refine ⟨C,F,hc,hy,hv,?_⟩
  intro t ht
  obtain ⟨ht', hp, ha, hs⟩ := hf t ht
  exact ⟨ht', hgood A α t hA hα hp ht' ha hs⟩

end CollatzLocal.Narrow
end
