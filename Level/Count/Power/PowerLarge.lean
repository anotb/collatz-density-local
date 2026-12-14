module

public import Level.Five.PrefixCrestFinal

/-!
# A flexible cutoff in the three-weight estimate

The old scalar tables allow any nonnegative price on their final
binomial tail, including zero. The new tail is charged separately at
the earlier stopping depth.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five Five.Marked Five.Weight
noncomputable section

theorem power_large_cut {s u k M D : ℕ} (hD : 0 < D) (hn : k + M = u + 15) (hM : 63 ≤ M) (hm : M < 8192)
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P)
    (hreg : ∀ j, D ≤ s - j → P * price s (k + M) j x f ≤ envelope (Medium.s₀ u) j) :
    P * ‖dft s x f‖ ≤ Large.cost u k M s 0 +
      P * avg (k+M) (fun j => if s-j < D then 1 else 0) := by
  let y : ℝ := Medium.s₀ u
  let I : Finset ℕ := {0, 1, 2}
  let A (i : ℕ) := if i = 0 then aT y else if i = 1 then aB y else 1
  let Z (i : ℕ) := if i = 0 then Swap.t else if i = 1 then b else c
  have hI : I.Nonempty := ⟨0, by simp [I]⟩
  have hA (i : ℕ) (_hi : i ∈ I) : 0 ≤ A i := by
    unfold A
    split_ifs
    · exact (aT_pos _).le
    · exact (aB_pos _).le
    · exact zero_le_one
  have hZ (i : ℕ) (_hi : i ∈ I) : 1 ≤ Z i := by
    unfold Z
    split_ifs
    · exact t_gt_one.le
    · exact b_gt_one.le
    · exact c_gt_one.le
  have ht (i : ℕ) (_hi : i ∈ I) : Z i ≤ 41 / 40 := by
    unfold Z
    split_ifs
    · exact le_rfl
    · exact b_lt_t.le
    · exact (c_lt_b.trans b_lt_t).le
  let T : Set ℕ := {j | D ≤ s - j}
  let off (j : ℕ) : ℝ := P * (if s - j < D then 1 else 0)
  have hT (j : ℕ) (_hj : j ≤ k + M) (hjT : j ∈ T) : j < s := by
    change D ≤ s - j at hjT
    omega
  have hoff (j : ℕ) (_hj : j ≤ k + M) : 0 ≤ off j := by unfold off; split <;> positivity
  have hbad (j : ℕ) (_hj : j ≤ k + M) (hjT : j ∉ T) :
      P * price s (k + M) j x f ≤ off j := by
    change ¬D ≤ s - j at hjT
    unfold off
    rw [ite_eq_left (lt_of_not_ge hjT)]
    exact mul_le_mul_of_nonneg_left (hf.price_le_one ..) hP
  have hgood (j : ℕ) (_hj : j ≤ k + M) (hjT : j ∈ T) :
      P * price s (k + M) j x f ≤ I.sup' hI (fun i => A i * Z i ^ j) := by
    change D ≤ s - j at hjT
    refine (hreg j (by omega)).trans ?_
    rw [envelope]
    refine max_le ((le_sup'_iff hI).mpr ⟨0, by simp [I], le_rfl⟩) (max_le
      ((le_sup'_iff hI).mpr ⟨1, by simp [I], le_rfl⟩) ?_)
    exact (le_sup'_iff hI).mpr ⟨2, by simp [I], by simp [A, Z]⟩
  refine (block_bound (r := 14) hn hM (by decide) hm (by omega) hx ha hb hf hP
    hT off hoff hbad hI A Z hA hZ ht hgood).trans_eq ?_
  have hsum (F : ℕ → ℝ) : ∑ i ∈ I, F i = F 0 + (F 1 + F 2) := by simp [I]
  unfold off
  rw [hsum, hsum, avg_mul]
  simp [A, Z, y, Large.cost]

theorem power_large {s u : ℕ} (hl : 550 ≤ u) (hu : u ≤ 6000)
    (hy : 200 * (u+1) < 317*s)
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P)
    (hreg : ∀ j, 85 ≤ s-j → P * price s (u+15) j x f ≤ Weight.P s / Weight.P (s-j))
    (hoff : P * avg (u+15) (fun j => if s-j < 85 then 1 else 0) ≤ 1/200) :
    P * ‖dft s x f‖ < 1 := by
  have hy' : Medium.s₀ u ≤ s := by unfold Medium.s₀; omega
  have h₀ : (205 : ℝ) ≤ Medium.s₀ u := by
    exact_mod_cast (show 205 ≤ Medium.s₀ u by unfold Medium.s₀; omega)
  have h₁ : (0 : ℝ) ≤ 13 / 5 * Swap.t ^ (s-4) := by unfold Swap.t; positivity
  have hc {k M : ℕ} (hn : k+M = u+15) (hm : 63 ≤ M) (ht : M < 8192)
      (hp : Large.cost u k M s 0 < 0.99) : P * ‖dft s x f‖ < 1 := by
    refine lt_of_le_of_lt (power_large_cut (by decide : 0 < 85) hn hm ht hx ha hb hf hP ?_) ?_
    · intro j hj
      rw [hn]
      exact (hreg j hj).trans (Weight.long h₀ (Nat.cast_le.mpr hy') (by omega))
    rw [hn]
    linarith only [hp,hoff]
  rcases le_total u 1000 with h | h
  · exact hc (k := 320) (M := u - 305) (by omega) (by omega) (by omega)
      (Large.covered320.price hl h (by omega) hy' h₁)
  exact hc (k := 440) (M := u - 425) (by omega) (by omega) (by omega)
    (Large.covered440.price h hu (by omega) hy' h₁)

end
end CollatzLocal.Narrow
end
