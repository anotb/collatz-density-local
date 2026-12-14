module

public import Level.Five.HeadCollisionDefs
public import Level.FixedTime.Terminal

/-!
# Native entrance at the 1028-bit cut

Preparation only observes the first 1028 bits. The clock then stops at
the 2044th one. The lower bound can use any subset of the eligible heads.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

def NativePrep (P : Finset BWord) : Prop :=
  ∀ w ∈ P, w.length = 1028 ∧ 434 ≤ ones w ∧ ones w ≤ 519 ∧
    59 / 64 < (boff w : ℝ) ∧ (boff w : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 ∧
    headResidue 41 w = ↑(23967703934892055739 : ℕ)

def nativeInitial (P : Finset BWord) : Finset BWord :=
  (wordsUpTo 4223).filter fun w =>
    ones w = 2044 ∧ w.getLast? = some true ∧ 4088 ≤ w.length ∧ w.take 1028 ∈ P

theorem mem_nativeInitial {P : Finset BWord} {w : BWord} :
    w ∈ nativeInitial P ↔ w.length ≤ 4223 ∧ ones w = 2044 ∧
      w.getLast? = some true ∧ 4088 ≤ w.length ∧ w.take 1028 ∈ P := by
  rw [nativeInitial, mem_filter, mem_wordsUpTo]

end CollatzLocal.Narrow
end
