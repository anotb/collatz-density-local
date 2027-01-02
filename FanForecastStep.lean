module
public import FanForecastDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The credited singleton depends only on the first guess, even before its own letter is read. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Forecast
open Finset Prefix
set_option maxHeartbeats 1500000

def reserve (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (s i n k Z J : ℕ) : ℝ :=
  if s < n then pool A r Q i 2 k Z J else pool A r Q i 1 k Z J

def branch (A : Finset ℕ) (r : ℕ → ℕ) (Q : Bool → ℝ) (s i n k Z J : ℕ) : ℝ :=
  if s < n then pool A r Q i 1 k Z J else slots A r i Z J

variable {A : Finset ℕ} {r : ℕ → ℕ} {Q : Bool → ℝ}
  {s i n k Z J : ℕ} {u : List Bool} {a : Item}

theorem reserve_sum :
    reserve A r Q s i n k Z J =
      2 * ∑ u ∈ words 1, qprod Q u *
        branch A r Q s (i+1) n (k-rank u) (nextZ i k Z u) J := by
  by_cases h : s < n
  · simp only [reserve,branch,ite_eq_left h,pair_pool]
  · simp only [reserve,branch,ite_eq_right h,pool,pow_one]

theorem reserve_eq (h : Node A r i (n+1) k Z J a) :
    reserve A r Q s i n k Z J = charge A r Q a.1 s i n a.2 * slots A r i Z J := by
  rw [reserve,charge,h.weight]
  split
  · have h₂ : Node A r i (2+(n-1)) k Z J a := by
      rw [show 2+(n-1) = n+1 by omega]
      exact h
    exact h₂.pool_eq (by decide)
  · have h₁ : Node A r i (1+n) k Z J a := by rw [Nat.add_comm]; exact h
    exact h₁.pool_eq (by decide)

theorem reserve_pos (h : Node A r i (n+1) k Z J a) (hQ : ∀ e, 0 < Q e) :
    0 < reserve A r Q s i n k Z J := by
  rw [reserve_eq h]
  exact mul_pos (charge_pos hQ h.mem h.len) h.slots_pos

theorem branch_eq (h : Node A r i n k Z J a) :
    branch A r Q s i n k Z J = credit A r Q a.1 s i n a.2 * slots A r i Z J := by
  rw [branch,credit,h.weight]
  split
  · have h₁ : Node A r i (1+(n-1)) k Z J a := by
      rw [show 1+(n-1) = n by omega]
      exact h
    exact h₁.pool_eq (by decide)
  · rw [one_mul]

theorem branch_nonneg (hQ : ∀ e, 0 < Q e) : 0 ≤ branch A r Q s i n k Z J := by
  rw [branch]
  split
  · rw [pool]
    exact mul_nonneg (by positivity) (sum_nonneg fun v _ =>
      mul_nonneg (qprod_pos hQ v).le (slots_nonneg _ _ _ _ _))
  · exact slots_nonneg _ _ _ _ _

theorem reweight (h : Node A r i (n+1) k Z J a)
    (hQ : ∀ e, 0 < Q e) (hu : block n a = u) :
    value A r Q s i (n+1) a * reserve A r Q s i n k Z J =
      2 * (qprod Q u * (value A r Q s (i+1) n (cut n a) *
        credit A r Q (cut n a).1 s (i+1) n (cut n a).2)) * slots A r i Z J := by
  subst u
  have hq : qprod Q a.2 = qprod Q (cut n a).2 * qprod Q (block n a) := by
    rw [← append_qprod,recover]
  have hl : (cut n a).2.length = n := by
    change (a.2.take n).length = n
    rw [List.length_take,h.len]
    omega
  have hb := charge_pos (r:=r) (i:=i) (s:=s) hQ h.mem h.len
  have hc := credit_pos (r:=r) (i:=i+1) (s:=s) hQ h.mem hl
  have ht := den_pos (r:=r) (i:=i+1) (s:=s) hQ h.mem hl
  rw [reserve_eq h,value,value,pow_succ,hq,den]
  change (2^n * 2 * (qprod Q (cut n a).2 * qprod Q (block n a)) /
      (charge A r Q a.1 s i n a.2 / credit A r Q a.1 s (i+1) n (cut n a).2 *
        den A r Q a.1 s (i+1) n (cut n a).2)) * _ = _
  simp only [show (cut n a).1 = a.1 from rfl]
  field_simp

#print axioms reserve_sum
#print axioms reweight
end CollatzLocal.TritCube.Path.Fan.Forecast
end
end
