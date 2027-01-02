module
public import FanForecastPair
import Mathlib.Tactic.Positivity

/-!
# Single-step guesses with a one-bit forecast

At date n+1 the current block supplies the price. If n exceeds the
startup cutoff s this is the two-bit price divided by the next singleton
price. The second letter is still undecided.
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Prefix
set_option maxHeartbeats 1500000

def charge (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (x s i n : ℕ)
    (w : List Bool) : ℝ :=
  if s < n then D A r Q x i 2 (rank w) (w.drop (n-1))
  else D A r Q x i 1 (rank w) (w.drop n)

def credit (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (x s i n : ℕ)
    (w : List Bool) : ℝ :=
  if s < n then D A r Q x i 1 (rank w) (w.drop (n-1)) else 1

def den (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (x s : ℕ) :
    ℕ → ℕ → List Bool → ℝ
  | _, 0, _ => 1
  | i, n+1, w => charge A r Q x s i n w / credit A r Q x s (i+1) n (w.take n) *
      den A r Q x s (i+1) n (w.take n)

def value (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (s i n : ℕ) (a : Item) : ℝ :=
  2^n * qprod Q a.2 / den A r Q a.1 s i n a.2

def decode (l t : ℕ) (A : Finset ℕ) (Q : Bool → ℝ) (s : ℕ) (a : Item) : ℝ :=
  (2:ℝ)^t / A.card * qprod Q a.2 / den A (code l t) Q a.1 s 0 t a.2

def dateD (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (x t : ℕ) (w : List Bool)
    (j d : ℕ) : ℝ :=
  D A r Q x (t-j) d (rank (w.take j)) ((w.take j).drop (j-d))

def reader (l t : ℕ) (A : Finset ℕ) (Q : Bool → ℝ) (s : ℕ) (a : Item) : ℝ :=
  let f := dateD A (code l t) Q a.1 t a.2
  (∑ j ∈ range s, lg (f (j+1) 1)) + lg (f t 1) +
    ∑ j ∈ range (t-(s+1)), (lg (f (s+2+j) 2) - lg (f (s+2+j) 1))

variable {A : Finset ℕ} {r : ℕ → ℕ} {Q : Bool → ℝ}
  {x s i n j d l t : ℕ} {w : List Bool} {a : Item}

theorem dateD_pos (hQ : ∀ e, 0 < Q e) (hx : x ∈ A) (hj : j ≤ w.length) (hd : d ≤ j) :
    0 < dateD A r Q x t w j d := by
  apply D_pos hQ hx
  rw [List.length_drop,List.length_take]
  omega

theorem charge_pos (hQ : ∀ e, 0 < Q e) (hx : x ∈ A) (hw : w.length = n+1) :
    0 < charge A r Q x s i n w := by
  unfold charge
  split <;> apply D_pos hQ hx <;> rw [List.length_drop] <;> omega

theorem credit_pos (hQ : ∀ e, 0 < Q e) (hx : x ∈ A) (hw : w.length = n) :
    0 < credit A r Q x s i n w := by
  unfold credit
  split
  · apply D_pos hQ hx
    rw [List.length_drop]
    omega
  exact zero_lt_one

theorem den_pos (hQ : ∀ e, 0 < Q e) (hx : x ∈ A) (hw : w.length = n) :
    0 < den A r Q x s i n w := by
  induction n generalizing i w with
  | zero => simp [den]
  | succ n ih =>
    have h : (w.take n).length = n := by rw [List.length_take]; omega
    rw [den]
    exact mul_pos (div_pos (charge_pos hQ hx hw) (credit_pos hQ hx h)) (ih h)

theorem decode_pos (hQ : ∀ e, 0 < Q e) (hx : a.1 ∈ A) (hw : a.2.length = t) :
    0 < decode l t A Q s a := by
  have hA : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨_,hx⟩)
  exact div_pos (mul_pos (div_pos (by positivity) hA) (qprod_pos hQ _)) (den_pos hQ hx hw)

#print axioms decode_pos
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
