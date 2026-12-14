module

public import Level.Count.Tree.TreePath
import Mathlib.Data.Nat.ModEq

/-!
# The finite inequalities for the principal tree

The three parent classes are 9h+2, 9h+5 and 9h+8. The weight of an
integer 3i+2 is indexed by i modulo the chosen period. Testing h through
a complete period includes every lift of the two possible extra arms.
-/

@[expose] public section
namespace CollatzLocal.Narrow

def weightAt (M : ℕ) (v : ℕ → ℕ) (i : ℕ) : ℕ := v (i % M)

def armRow (w : ℕ → ℕ) (h : ℕ) : Prop :=
  268435456 * w (3 * h + 0) ≤ 76981049 * w (12 * h + 2) + 207142911 * w (4 * h + 0) ∧
  268435456 * w (3 * h + 0) ≤ 220 * (76981049 * w (12 * h + 2)) ∧
  268435456 * w (3 * h + 1) ≤ 76981049 * w (12 * h + 6) ∧
  268435456 * w (3 * h + 2) ≤ 76981049 * w (12 * h + 10) + 386810365 * w (2 * h + 1) ∧
  268435456 * w (3 * h + 2) ≤ 220 * (76981049 * w (12 * h + 10))

structure RowTable (M : ℕ) (v : ℕ → ℕ) : Prop where
  period : 0 < M
  tip : 0 < weightAt M v 1
  maximum : ∀ i < M, v i ≤ 61 * weightAt M v 1
  rows : ∀ h < M, armRow (weightAt M v) h

def PrincipalTable : Prop := ∃ M v, RowTable M v

variable {M : ℕ} {v : ℕ → ℕ}

theorem RowTable.all (c : RowTable M v) (h : ℕ) : armRow (weightAt M v) h := by
  have hr := c.rows (h % M) (Nat.mod_lt _ c.period)
  have he (a b : ℕ) : weightAt M v (a * (h % M) + b) = weightAt M v (a * h + b) :=
    congrArg v (((Nat.mod_modEq h M).mul_left a).add_right b)
  simpa only [armRow, he] using hr

def raw (M : ℕ) (v : ℕ → ℕ) (x : ℕ) := weightAt M v (x / 3)

theorem RowTable.bound (c : RowTable M v) (x : ℕ) :
    raw M v x ≤ 61 * raw M v 5 := c.maximum _ (Nat.mod_lt _ c.period)

theorem RowTable.expand (c : RowTable M v) {x : ℕ} (hx : x % 3 = 2) :
    268435456 * raw M v x ≤ 76981049 * raw M v (4 * x) ∨
    (268435456 * raw M v x ≤ 220 * (76981049 * raw M v (4 * x)) ∧
      ∃ y b f : ℕ, Second x y ∧ 3 * y ≤ f * x ∧ 0 < f ∧ 0 < b ∧
        b ^ 1000 * f ^ 901 ≤ 268435456 ^ 1000 * 3 ^ 901 ∧
        268435456 * raw M v x ≤ 76981049 * raw M v (4 * x) + b * raw M v y) := by
  let h := x / 9
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := c.all h
  rcases (show x = 9 * h + 2 ∨ x = 9 * h + 5 ∨ x = 9 * h + 8 by unfold h; omega) with
    he | he | he
  · have ha : raw M v x = weightAt M v (3 * h + 0) := by
      rw [raw, show x / 3 = 3 * h + 0 by omega]
    have hb : raw M v (4 * x) = weightAt M v (12 * h + 2) := by
      rw [raw, show 4 * x / 3 = 12 * h + 2 by omega]
    rw [ha,hb]
    refine Or.inr ⟨h₁, 12 * h + 2, 207142911, 4, ?_, by omega, by decide, by decide,
      by decide +kernel, ?_⟩
    · exact ⟨by omega, 6 * h + 1, 1, by decide, ⟨3 * h, by omega⟩, by omega, by omega⟩
    · rw [raw, show (12 * h + 2) / 3 = 4 * h + 0 by omega]
      exact h₀
  · left
    rw [raw,raw,show x / 3 = 3 * h + 1 by omega, show 4 * x / 3 = 12 * h + 6 by omega]
    exact h₂
  · have ha : raw M v x = weightAt M v (3 * h + 2) := by
      rw [raw, show x / 3 = 3 * h + 2 by omega]
    have hb : raw M v (4 * x) = weightAt M v (12 * h + 10) := by
      rw [raw, show 4 * x / 3 = 12 * h + 10 by omega]
    rw [ha,hb]
    refine Or.inr ⟨h₄, 6 * h + 5, 386810365, 2, ?_, by omega, by decide, by decide,
      by decide +kernel, ?_⟩
    · exact ⟨by omega, 6 * h + 5, 0, by decide, ⟨3 * h + 2, by omega⟩, by omega, by omega⟩
    · rw [raw, show (6 * h + 5) / 3 = 2 * h + 1 by omega]
      exact h₃

end CollatzLocal.Narrow
end
