module

public import Level.Count.Lift.LiftCount

/-!
# Extending the halving budget

A single initial doubling swaps the two unit digits. The other trits are
permuted within their digit by the affine map with slope two.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens.Level.FixedTime

variable {G : Finset ℕ} {q R C i x C' x' : ℕ}

theorem Routed.double (h : Routed G q R C (2 * x)) : Routed G q R (C + 1) x := by
  obtain ⟨w, hw, hr, y, hy, hb, hc⟩ := h
  refine ⟨false :: w, by simp [hw], by simpa [ones] using hr, y, hy, hb, ?_⟩
  rw [Fold.numerator, pow_succ, mul_assoc]
  exact hc

theorem bad_succ (G : Finset ℕ) (hq : 0 < q) (R C i : ℕ) :
    bad G q R (C + 1) i ≤ bad G q R C (2 * i % 3) := by
  classical
  let n := q + R - 1
  let t := 2 * i / 3
  let f (X : ℕ) := (t + 2 * X) % 3 ^ n
  have hin : Set.InjOn f ↑(range (3 ^ n)) := by
    simpa only [pow_one, f] using high_injective 1 n t
  have he (X : ℕ) : 2 * i % 3 + 3 * f X ≡ 2 * (i + 3 * X) [MOD 3 ^ (q + R)] := by
    have hp : 3 ^ (q + R) = 3 * 3 ^ n := by
      rw [← pow_succ', show n + 1 = q + R by unfold n; omega]
    have heq : 2 * (i + 3 * X) = 2 * i % 3 + 3 * (t + 2 * X) := by
      unfold t
      omega
    rw [heq, hp]
    exact ((Nat.mod_modEq _ _).mul_left' 3).add_left _
  apply card_le_card_of_injOn f
  · intro X hX
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)), fun h => ?_⟩
    exact (mem_filter.mp hX).2 ((h.congr (he X)).double)
  · intro a ha b hb e
    exact hin (mem_filter.mp ha).1 (mem_filter.mp hb).1 e

theorem Deficit.succ (h : Deficit G q R C x) (hq : 0 < q) :
    Deficit G q R (C + 1) x := by
  intro i hi
  have hj : 2 * i % 3 = 1 ∨ 2 * i % 3 = 2 := by omega
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (bad_succ G hq R C i) _)).trans (h _ hj)

theorem Deficit.mono (h : Deficit G q R C x) (hq : 0 < q) (hC : C ≤ C') (hx : x' ≤ x) :
    Deficit G q R C' x' := by
  induction C', hC using Nat.le_induction with
  | base => exact h.weaken hx
  | succ _ _ ih => exact ih.succ hq

end CollatzLocal.Narrow
end
