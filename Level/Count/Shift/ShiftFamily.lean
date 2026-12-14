module

public import Level.Count.Lift.LiftGroup
import Mathlib.Tactic.Choose

/-!
# Releasing and advancing groups at different binary positions

A group's numerator is relative to its own starting position. Multiplication
by the corresponding power of two places it in the common sum. During each
path the displacements then all have the same binary scale.
-/

@[expose] public section
namespace CollatzLocal.Narrow.LiftReplay.Family

open Finset

variable {f x : ℕ → ℕ} {cap r g t m V : ℕ} {s s' : Family f cap} {u v : ℤ}

theorem drew_start (f : ℕ → ℕ) (cap r : ℕ) (x : ℕ → ℕ) :
    Drew r x 0 0 (start f cap) 0 :=
  ⟨fun _ _ => rfl, fun _ => 0, fun i hi => (Nat.not_lt_zero i hi).elim, by simp⟩

theorem Drew.gain (h : Drew r x g t s V) :
    score (g + 1) s = score g s + Gauss.radius (f (g + 1)) cap := by
  change (∑ i ∈ range (g + 1), (s i).score) = (∑ i ∈ range g, (s i).score) + _
  rw [sum_range_succ, h.1 g le_rfl, Group.score_start]

theorem Drew.release (h : Drew r x g (x g) s V) : Drew r x (g + 1) (x g) s V := by
  obtain ⟨hrest,Z,hZ,hV⟩ := h
  let Y (i : ℕ) := if i = g then 0 else Z i
  refine ⟨fun i hi => hrest i (by omega), Y, ?_, ?_⟩
  · intro i hi
    by_cases he : i = g
    · subst i
      rw [hrest g le_rfl, show Y g = 0 by simp [Y]]
      exact Group.written_start _ _ _ _
    rw [show Y i = Z i from ite_eq_right he]
    exact hZ i (by omega)
  rw [sum_range_succ, show Y g = 0 by simp [Y], mul_zero, add_zero, ← hV]
  apply sum_congr rfl
  intro i hi
  rw [show Y i = Z i from ite_eq_right (mem_range.mp hi).ne]

theorem Drew.advance (h : Drew r x g t s V) (hm : ∀ i, i < g → x i ≤ t)
    (hp : Path (step r u g) m s s' v) (hc : cap ≤ r) :
    ∃ W, Drew r x g (t + m) s' W ∧ u * (W : ℤ) = u * V + 2 ^ t * v := by
  obtain ⟨hrest,Z,hZ,hV⟩ := h
  obtain ⟨a,ha,hfix,hv⟩ := hp.parallel_split
  choose! Y hY hE using fun i hi =>
    (hZ i hi).advance (ha i (mem_range.mpr hi)) hc
  refine ⟨∑ i ∈ range g, 2 ^ x i * Y i, ⟨?_, Y, ?_, rfl⟩, ?_⟩
  · intro i hi
    exact (hfix i (fun h => (mem_range.mp h).not_ge hi)).symm.trans (hrest i hi)
  · intro i hi
    rw [show t + m - x i = t - x i + m by have := hm i hi; omega]
    exact hY i hi
  rw [← hV, hv]
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have ht := hm i (mem_range.mp hi)
  have hpow : (2 : ℤ) ^ t = 2 ^ x i * 2 ^ (t - x i) := by
    rw [← pow_add, Nat.add_sub_of_le ht]
  rw [mul_left_comm, hE i (mem_range.mp hi), hpow]
  ring

end CollatzLocal.Narrow.LiftReplay.Family
end
