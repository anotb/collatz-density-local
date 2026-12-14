module

public import Level.Count.Comparison.CompactPayload
public import Level.Count.Lift.LiftSlot
import Mathlib.Algebra.BigOperators.Fin

/-!
# Closing a group of marked words

Pair each word with one occurrence of a slot label, add the individual
binary congruences and sum the two bounds.  Reordering the labels does
not change the accumulated numerator or its ternary congruence.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay

variable {r x y D H : ℕ} {cost : ℕ → ℕ} {slots slots' : List ℕ}

theorem Readings.perm (h : Readings r x y D cost slots H) (hp : slots.Perm slots') :
    Readings r x y D cost slots' H := by
  induction hp generalizing H with
  | nil => exact h
  | cons _ _ ih =>
    cases h with
    | cons hj hs => exact .cons hj (ih hs)
  | swap _ _ _ =>
    cases h with
    | cons hj hs =>
      cases hs with
      | cons hk ht =>
        rw [Nat.add_left_comm]
        exact .cons hk (.cons hj ht)
  | trans _ _ ih jh => exact jh (ih h)

theorem Readings.modEq (h : Readings r x y D cost slots H) :
    H + slots.length * (3 ^ r * y) ≡ slots.length * (2 ^ D * x) [MOD 3 ^ (r + 1)] := by
  induction h with
  | nil => simp [Nat.ModEq]
  | @cons j slots H t hj _ ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.succ_mul,
      show H + t + (slots.length * (3 ^ r * y) + 3 ^ r * y) =
        H + 3 ^ r * y + (t + slots.length * (3 ^ r * y)) by omega,
      add_comm (slots.length * (2 ^ D * x)) (2 ^ D * x)]
    exact hj.1.add ih

end CollatzLocal.Narrow.LiftReplay

namespace CollatzLocal.Narrow.Block
open CollatzPosDens.Level.FixedTime CollatzLocal.Narrow.LiftReplay

variable {n r d x y D b z A B C t : ℕ} {f : Fin n → ℕ} {cost : ℕ → ℕ} {slots : List ℕ}

private theorem read_group (values : Fin n → ℕ) (len : slots.length = n)
    (hc : ∀ j ∈ slots, ∀ i, ∃ H, Slot r x y D (cost j) H ∧
      H ≡ values i [MOD 2 ^ t] ∧ A ≤ H + B ∧ H ≤ A + C) :
    ∃ H, Readings r x y D cost slots H ∧ H ≡ ∑ i, values i [MOD 2 ^ t] ∧
      n * A ≤ H + n * B ∧ H ≤ n * A + n * C := by
  induction n generalizing slots with
  | zero =>
    have hs : slots = [] := List.length_eq_zero_iff.mp len
    subst slots
    exact ⟨0, .nil, by rw [Fin.sum_univ_zero], by simp, by simp⟩
  | succ n ih =>
    cases slots with
    | nil => simp at len
    | cons j slots =>
      have hl : slots.length = n := Nat.succ.inj len
      obtain ⟨H, hH, hmod, hlo, hhi⟩ := hc j (by simp) 0
      obtain ⟨W, hW, wmod, wlo, whi⟩ := ih (fun i => values i.succ) hl
        (fun l h i => hc l (List.mem_cons_of_mem j h) i.succ)
      refine ⟨H + W, .cons hH hW, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_succ]
        exact hmod.add wmod
      · rw [Nat.succ_mul, Nat.succ_mul]
        omega
      · rw [Nat.succ_mul, Nat.succ_mul]
        omega

theorem Payload.close (h : Payload r d f z) (len : slots.length = n)
    (hc : ∀ j ∈ slots, ∀ i, ∀ w : BWord, w.length = d → ones w = f i →
      ∃ H, Slot r x y D (cost j) H ∧
        H ≡ 2 ^ b * (3 ^ (r - f i) * Fold.numerator w) [MOD 2 ^ t] ∧
        A ≤ H + B ∧ H ≤ A + C) :
    ∃ H, Readings r x y D cost slots H ∧ H ≡ 2 ^ b * z [MOD 2 ^ t] ∧
      n * A ≤ H + n * B ∧ H ≤ n * A + n * C := by
  obtain ⟨w, hw, hz⟩ := h
  obtain ⟨H, hr, hm, hlo, hhi⟩ := read_group
    (fun i => 2 ^ b * (3 ^ (r - f i) * Fold.numerator (w i))) len
    (fun j hj i => hc j hj i (w i) (hw i).1 (hw i).2)
  rw [← Finset.mul_sum, hz] at hm
  exact ⟨H, hr, hm, hlo, hhi⟩

end CollatzLocal.Narrow.Block
end
