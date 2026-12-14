module

public import Level.Count.Base.GateDefectBase

/-!
# Testing an approximate row against the exact continuation

An error in slot j uses the price of slot j at that date. There is no
need to enlarge its price when later bits would add further ones.
-/

@[expose] public section

namespace CollatzLocal.Five.Residual
open Finset CollatzPosDens

noncomputable section

variable {s : ℕ}

def push (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (t j : ℕ) : ℂ :=
  (if j ≤ t then a t j / 2 else 0) +
    (if j = 0 then 0 else a t (j-1) * turn x t (j-1) / 2)

def residual (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (t j : ℕ) : ℂ :=
  push x a t j - a (t+1) j

def pair (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ j ∈ range (t+1), a t j * rest x t j

theorem one_row (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (t : ℕ) :
    (∑ j ∈ range (t+2), push x a t j * rest x (t+1) j) = pair x a t := by
  let p := rest x (t+1)
  have h₀ : (∑ j ∈ range (t+2), (if j ≤ t then a t j / 2 else 0) * p j) =
      ∑ j ∈ range (t+1), a t j / 2 * p j := by
    rw [sum_range_succ, ite_eq_right (by omega : ¬t+1 ≤ t), zero_mul, add_zero]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (mem_range_succ_iff.mp hj)]
  have h₁ : (∑ j ∈ range (t+2),
      (if j = 0 then 0 else a t (j-1) * turn x t (j-1) / 2) * p j) =
      ∑ j ∈ range (t+1), a t j * turn x t j / 2 * p (j+1) := by
    rw [sum_range_succ']
    simp
  simp only [push, add_mul, sum_add_distrib]
  rw [h₀, h₁, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  dsimp [p]
  linear_combination -a t j / 2 * step x t j

theorem identity (x : ResidueGroup s) (a : ℕ → ℕ → ℂ) (h : a 0 0 = 1) (n : ℕ) :
    refLawDft s x = pair x a n +
       ∑ t ∈ range n, ∑ j ∈ range (t+2), residual x a t j * rest x (t+1) j := by
  induction n with
  | zero => simp [pair, h, first]
  | succ n ih =>
    rw [ih, sum_range_succ]
    have ht : (∑ j ∈ range (n+2), residual x a n j * rest x (n+1) j) =
        pair x a n - pair x a (n+1) := by
      simp only [residual, sub_mul, sum_sub_distrib, one_row]
      rfl
    rw [ht]
    ring

end

end CollatzLocal.Five.Residual
end
