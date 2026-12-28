module

public import DensityTerminal
public import Level.Five.GateNarrowMid

/-!
# Charging only the possible earlier blocks

A proper suffix with r ones decreases the height by at most .585r.
Thus the upper endpoint of a completed block rules out first crossings
inside the block whenever the displayed integer test fails. The final
partial block uses a lower cap of 1300000 on the adverse deviation.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Book

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

def reachable (j i : ℕ) :=
  415 * (d (j+3) - 1) ≤ 1960000 + 416 * d (i+1) + 1000 * hi (i+1) +
    585 * (d (i+1) - d i)

instance (j i : ℕ) : Decidable (reachable j i) := by unfold reachable; infer_instance

def charge (j i : ℕ) := if reachable j i then lo i + hi i + 1 else 0
def lastCharge (j : ℕ) := min (lo j) 1300000 + hi j + 1
def bill (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => bill j i + charge j i

def valid (j : ℕ) : Bool :=
  decide (nextQ j ≤ 80000000 ∧ 376 * (bill j j + lastCharge j) ≤ 1020000000)

def scan : ℕ → Bool
  | 0 => true
  | j+1 => valid j && scan j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem checked : scan 253 = true := by decide +kernel

private theorem valid_at {j n : ℕ} (h : scan n = true) (hj : j < n) : valid j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | h'
    · exact h.1
    exact ih h.2 h'

theorem grid_data {j : ℕ} (hj : j < 253) :
    nextQ j ≤ 80000000 ∧
    0.376 * ((bill j j : ℝ) + lastCharge j) ≤ 1029134.184 := by
  have h := valid_at checked hj
  rw [valid, decide_eq_true_eq] at h
  have he : 376 * ((bill j j : ℝ) + lastCharge j) ≤ 1020000000 := by exact_mod_cast h.2
  exact ⟨h.1, by linarith only [he]⟩

def lastWindow (j : ℕ) := Icc (2*d j - min (lo j) 1300000) (2*d j + hi j)

theorem last_card {j : ℕ} (hj : j < 256) : (lastWindow j).card = lastCharge j := by
  rw [lastWindow, Nat.card_Icc, lastCharge]
  have := (grid hj).left
  omega

theorem last_mem {j S : ℕ} (hs : S ∈ window j) :
    S ∈ lastWindow j ↔ 2 * d j ≤ S + 1300000 := by
  rw [mem_window] at hs
  rw [lastWindow, mem_Icc]
  omega

#print axioms checked
#print axioms grid_data
#print axioms last_card

end CollatzLocal.Narrow.Fourth.Book
end
