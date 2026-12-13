module

public import Level.Header.Top

/-!
# Sums of translations from a single reference row
-/

@[expose] public section
namespace FourRoute.Wide

open Finset
open scoped Pointwise
open Route (P)

def SumShift (L D : ℕ) (z y s : ℤ) : Prop :=
  ∃ v : ℕ → ℤ, (∀ i < L, IsShift D z y (v i)) ∧ ∑ i ∈ range L, v i = s

theorem SumShift.mem {L D : ℕ} {z y t : ℤ} (h : SumShift L D z y t) (n : ℕ) :
    (t : ZMod (P n)) ∈ L • shifts n D z y := by
  obtain ⟨v, hv, rfl⟩ := h
  rw [Int.cast_sum]
  induction L with
  | zero =>
    rw [range_zero, sum_empty, zero_nsmul]
    exact Finset.zero_mem_zero
  | succ L ih =>
    rw [sum_range_succ, succ_nsmul]
    exact Finset.add_mem_add (ih fun i hi => hv i (Nat.lt_succ_of_lt hi))
      ((hv L L.lt_succ_self).mem n)

theorem SumShift.snoc {L D : ℕ} {z y v t : ℤ}
    (h : SumShift L D z y v) (ht : IsShift D z y t) : SumShift (L + 1) D z y (v + t) := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨fun i => if i = L then t else f i, ?_, ?_⟩
  · intro i hi
    change IsShift D z y (if i = L then t else f i)
    by_cases h : i = L
    · rwa [ite_eq_left h]
    · rw [ite_eq_right h]
      exact hf i (by omega)
  · rw [sum_range_succ, ite_eq_left rfl]
    exact congrArg (· + t) (sum_congr rfl fun i hi => ite_eq_right (mem_range.mp hi).ne)

theorem SumShift.add {L K D : ℕ} {z y v t : ℤ}
    (h : SumShift L D z y v) (h' : SumShift K D z y t) : SumShift (L + K) D z y (v + t) := by
  obtain ⟨f, hf, rfl⟩ := h'
  induction K with
  | zero => simpa using h
  | succ K ih =>
    rw [sum_range_succ, ← add_assoc v]
    exact (ih fun i hi => hf i (Nat.lt_succ_of_lt hi)).snoc (hf K K.lt_succ_self)

theorem SumShift.pad {L K D : ℕ} {z y b a : ℤ} (h : SumShift L D z y (a + L * b))
    (hb : IsShift D z y b) (hl : L ≤ K) : SumShift K D z y (a + K * b) := by
  induction K, hl using Nat.le_induction with
  | base => exact h
  | succ K _ ih =>
    have hsum := ih.snoc hb
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact hsum

/-- Realize a change a from j copies of the same reference b. -/
structure Move (m D : ℕ) (z y b : ℤ) (j : ℕ) (a : ℤ) : Prop where
  sum : SumShift j D z y (a + j * b)
  bound : |a| ≤ (j : ℤ) * 2 ^ (m + 33)

theorem Move.add {m D j k : ℕ} {z y b x u : ℤ} (h : Move m D z y b j x)
    (g : Move m D z y b k u) : Move m D z y b (j+k) (x+u) := by
  constructor
  · rw [Nat.cast_add, add_mul, add_add_add_comm]
    exact h.sum.add g.sum
  · rw [Nat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h.bound g.bound)

theorem single {m D : ℕ} {z y a b : ℤ} (hb : Small m D z y b) (ha : Small m D z y a) :
    Move m D z y b 1 (a-b) := by
  constructor
  · rw [Nat.cast_one, one_mul, sub_add_cancel]
    exact ⟨fun _ => a, fun _ _ => ha.1, by simp⟩
  · rw [Nat.cast_one, one_mul]
    exact ha.diff hb

theorem zero (m D : ℕ) (z y b : ℤ) : Move m D z y b 0 0 := by
  refine ⟨⟨fun _ => 0, fun i hi => (Nat.not_lt_zero _ hi).elim, by simp⟩, by simp⟩

end FourRoute.Wide
end
