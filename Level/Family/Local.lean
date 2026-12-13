module

public import Level.Family.Weights
public import Level.Five.BlockTrace
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The finite weight inequality on arbitrary unit vertices

Class membership of each child and its weight depend on the parent
modulo 729. The recurrence supplied by the finite table holds at every
height and for both possible unit digits.
-/

@[expose] public section
namespace FourRoute.Ten.Tree

open Finset

private theorem same_mod (u a : ℕ) : (2^a * (u % 729)) % 729 = (2^a * u) % 729 := by
  rw [Nat.mul_mod (2^a) (u % 729), Nat.mod_mod, ← Nat.mul_mod]

theorem edge_mod (u a : ℕ) : edge (u % 729) a = edge u a := by
  have h := same_mod u a
  let x := 2 ^ a * (u % 729)
  let y := 2 ^ a * u
  change x % 729 = y % 729 at h
  have hcond : x % 3 = 1 ∧ ¬3 ∣ (x-1)/3 ↔ y % 3 = 1 ∧ ¬3 ∣ (y-1)/3 := by omega
  have hval : x % 3 = 1 → ((x-1)/3) % 243 = ((y-1)/3) % 243 := by omega
  unfold edge child
  change (if x % 3 = 1 ∧ ¬3 ∣ (x-1)/3 then coeff a * val ((x-1)/3) else 0) =
    (if y % 3 = 1 ∧ ¬3 ∣ (y-1)/3 then coeff a * val ((y-1)/3) else 0)
  by_cases hh : y % 3 = 1 ∧ ¬3 ∣ (y-1)/3
  · rw [ite_eq_left (hcond.mpr hh), ite_eq_left hh]
    unfold val
    rw [hval (hcond.mpr hh).1]
  · rw [ite_eq_right (mt hcond.mp hh), ite_eq_right hh]

private theorem score_period (u k : ℕ) : score (u%729) k = score u k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [score, score, ih, edge_mod]

theorem table (u : ℕ) :
    101 * 10000000 * val u ≤ 100 * ∑ a ∈ range 16, edge u (a+1) := by
  have h := residue u
  have hu : val (u % 729) = val u := by
    unfold val
    rw [show u % 729 % 243 = u % 243 by omega]
  have hsum (k : ℕ) : score u k = ∑ a ∈ range k, edge u (a+1) := by
    induction k with
    | zero => simp [score]
    | succ k ih => rw [sum_range_succ, score, ih]
  rwa [hu, score_period, hsum] at h

def Legal (u a : ℕ) : Prop := 2 ^ a * u % 3 = 1 ∧ ¬3 ∣ child u a

instance (u a : ℕ) : Decidable (Legal u a) := by unfold Legal; infer_instance

theorem relation {u a : ℕ} (h : Legal u a) : 3 * child u a + 1 = 2 ^ a * u := by
  have he := h.1
  unfold child
  omega

theorem odd_child {u a : ℕ} (ha : 1 ≤ a) (h : Legal u a) : Odd (child u a) := by
  have hd : 2 ∣ 2 ^ a * u := (dvd_pow_self 2 (by omega : a ≠ 0)).trans (dvd_mul_right _ _)
  have he := relation h
  exact ⟨child u a / 2, by omega⟩

theorem child_step {u a : ℕ} (hu : Odd u) (ha : 1 ≤ a) (h : Legal u a) :
    collatzAccel (child u a) = u := by
  have htrace : Trace u (child u a) 1 a := by
    simpa only [Nat.zero_add] using (Trace.refl hu.pos).letter ha (odd_child ha h) (relation h)
  simpa using htrace.accel hu (odd_child ha h)

end FourRoute.Ten.Tree
end
