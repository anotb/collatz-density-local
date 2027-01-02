module
public import TritCubeBuyer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite expectations over genuine inverse words. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset

def lg (x : ℝ) := Real.log x / Real.log 2

abbrev Kernel := ℕ → Bool → ℝ

def prob (q : Kernel) (x : ℕ) (w : List Bool) := mass (fun _ => q) x w

def mean (q : Kernel) (x n : ℕ) (F : List Bool → ℝ) : ℝ :=
  ∑ w ∈ words n, prob q x w * F w

def avg (A : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ x ∈ A, f x) / A.card

structure Fair (q : Kernel) : Prop where
  nn : ∀ x e, 0 ≤ q x e
  total : ∀ x, q x false + q x true = 1
  action : ∀ x e, 0 < q x e → legal x e

theorem lg_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    lg (x*y) = lg x + lg y := by rw [lg,Real.log_mul hx hy,add_div]; rfl

theorem lg_pow (x : ℝ) (n : ℕ) : lg (x^n) = n * lg x := by
  simp only [lg,Real.log_pow,mul_div_assoc]

theorem lg_two : lg 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

#print axioms lg_two
end CollatzLocal.TritCube.Path.Fan
end
end
