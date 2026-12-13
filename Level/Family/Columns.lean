module

public import Level.Five.ClockCount
public import Level.Five.BlockTrace
public import CollatzPosDens.Maps.OrbitHitsSeedOnce

/-!
# Adding contributions from many starting points in the inverse tree

At any one depth in the odd inverse tree of 5, the sets of positive
integers visiting different vertices are disjoint. The visit times are
allowed to depend on the source and on the vertex.
-/

@[expose] public section
namespace CollatzLocal.Family

open Finset CollatzPosDens CollatzLocal.Five

/-- A restricted column of the inverse tree. -/
noncomputable def column (N u : ℕ) : Finset ℕ := by
  classical
  exact (clockBand N).filter (fun x => ∃ i, collatzAccel^[i] x = u)

theorem mem_column {N u x : ℕ} :
    x ∈ column N u ↔ x ∈ clockBand N ∧ ∃ i, collatzAccel^[i] x = u := by
  classical
  exact mem_filter

theorem five_path : FourRoute.Trace 1 5 1 4 :=
  (FourRoute.Trace.refl (by decide : 0 < 1)).letter
    (by decide : 1 ≤ 4) ⟨2, rfl⟩ rfl

private theorem unique_visit {f : ℕ → ℕ} {x v i j : ℕ}
    (h : ∀ d, f^[d] v = v → d = 0)
    (hi : f^[i] x = v) (hj : f^[j] x = v) : i = j := by
  rcases le_total i j with hij | hji
  · have h' : f^[j - i] v = v := by
      rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel hij, hj, hi]
    have hz := h _ h'
    omega
  · have h' : f^[i - j] v = v := by
      rw [← hj, ← Function.iterate_add_apply, Nat.sub_add_cancel hji, hi, hj]
    have hz := h _ h'
    omega

theorem five_once (d : ℕ) (hd : collatzAccel^[d] 5 = 5) : d = 0 := by
  cases d with
  | zero => rfl
  | succ d =>
    have h : collatzAccel 5 = 1 := five_path.accel odd_one ⟨2, rfl⟩
    rw [Function.iterate_succ_apply, h, Function.iterate_fixed collatzAccel_one d] at hd
    contradiction

theorem unique_vertex {j x u v : ℕ} (hu : collatzAccel^[j] u = 5)
    (hv : collatzAccel^[j] v = 5)
    (hx : ∃ i, collatzAccel^[i] x = u)
    (hy : ∃ i, collatzAccel^[i] x = v) : u = v := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨l, rfl⟩ := hy
  rw [← Function.iterate_add_apply] at hu hv
  have hit := unique_visit five_once hu hv
  rw [Nat.add_left_cancel hit]

theorem sum_columns (N : ℕ) {A : Finset ℕ} {j : ℕ}
    (ha : ∀ u ∈ A, collatzAccel^[j] u = 5) :
    ∑ u ∈ A, (column N u).card ≤ (clockBand N).card := by
  have hd : (A : Set ℕ).PairwiseDisjoint (column N) := by
    intro u hu v hv hne
    refine disjoint_left.mpr fun x hx hy => hne ?_
    exact unique_vertex (ha u hu) (ha v hv) (mem_column.mp hx).2 (mem_column.mp hy).2
  rw [← card_biUnion hd]
  apply card_le_card
  intro x hx
  obtain ⟨_, _, hm⟩ := mem_biUnion.mp hx
  exact (mem_column.mp hm).1

/-- Each vertex can have its own seed and hence its own weight. -/
theorem weighted_columns {A : Finset ℕ} {N j : ℕ} {w : ℕ → ℝ}
    (ha : ∀ u ∈ A, collatzAccel^[j] u = 5)
    (h : ∀ u ∈ A, (N : ℝ) * w u ≤ 2 ^ 14 * (column N u).card) :
    (N : ℝ) * ∑ u ∈ A, w u ≤ 2 ^ 14 * (clockBand N).card := by
  rw [mul_sum]
  refine le_trans (sum_le_sum h) ?_
  rw [← mul_sum, ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (sum_columns N ha)) (by positivity)

/-- A family of 2^a vertices reduces a common exponent by a. -/
theorem save {A : Finset ℕ} {N j a h P : ℕ}
    (ha : ∀ u ∈ A, collatzAccel^[j] u = 5) (hs : 2 ^ a ≤ A.card)
    (hc : ∀ u ∈ A, N ≤ 2 ^ P * (column N u).card)
    (he : a + h = P) : N ≤ 2 ^ h * (clockBand N).card := by
  subst P
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a)
  rw [← Nat.mul_assoc, ← pow_add]
  calc
    _ ≤ A.card * N := Nat.mul_le_mul_right _ hs
    _ = ∑ _u ∈ A, N := by simp
    _ ≤ ∑ u ∈ A, 2 ^ (a+h) * (column N u).card := sum_le_sum hc
    _ ≤ _ := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_columns N ha)

end CollatzLocal.Family
end
