module
public import FanCount
public import FanCore
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite decoder prices over a common support.  -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000

def live (l t : ℕ) (A : Finset ℕ) (q : Kernel) :=
  (A ×ˢ words t).filter (fun a => 0 < prob q a.1 a.2 ∧ code l t a.1 < 3^l)

def QMass (A : Finset ℕ) (q : Kernel) (a : Item) :=
  prob q a.1 a.2 / A.card

def fit (m : ℕ) (B : Finset ℕ) (a : Item) : Prop :=
  walk a.1 a.2 % 3^m ∈ B

structure Decoder (l t : ℕ) (A : Finset ℕ) (F : Item → ℝ) : Prop where
  pos : ∀ a : Item, a.1 ∈ A → sound t a → 0 < F a
  row : ∀ (S : Finset Item) (k j Z : ℕ),
      (∀ a ∈ S, a.1 ∈ A ∧ sound t a ∧ rank a.2 = k ∧
        turns l t a = j ∧ spot l t a = Z) → (∑ a ∈ S, F a) ≤ 1

structure Prior (G : ℕ → ℝ) : Prop where
  pos : ∀ k : ℕ, 0 < G k
  bound : ∀ s : Finset ℕ, (∑ k ∈ s, G k) ≤ 1

def refMass (l t m : ℕ) (G : ℕ → ℝ) (F : Item → ℝ) (a : Item) : ℝ :=
  3 / 2 * G (rank a.2) * (1/2)^(turns l t a+1) *
    (3^(rank a.2) / (3^l * 3^(rank a.2+m-l))) * F a

#print axioms refMass
end CollatzLocal.TritCube.Path.Fan
end
end
