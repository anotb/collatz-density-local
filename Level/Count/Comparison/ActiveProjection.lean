module

public import Level.Descent.Density.Projection

/-!
# Projecting the continuation of a fixed binary prefix

A binary affine map with d ones sends a fiber of precision r to a
fiber of precision r+d. Thus at any precision at least d, projection
of the transferred reference density just shortens its continuation.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {D q r : ℕ}

private theorem map_reduction (h : r ≤ q) (u : BWord) (z : ResidueGroup q) :
    residueReduction (Nat.add_le_add_right h (ones u)) (bresMap u q z) =
      bresMap u r (residueReduction h z) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, bresMap u q z = (m : ResidueGroup (q + ones u)) :=
    ⟨(bresMap u q z).val, by simp⟩
  obtain ⟨hv, hz⟩ := (bresMap_eq_intCast_iff u q m z).mp hm
  rw [hm, residueReduction_intCast]
  exact ((bresMap_eq_intCast_iff _ _ _ _).mpr
    ⟨hv, by rw [← hz, residueReduction_intCast]⟩).symm

private theorem pull_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (A : Finset β) (g : α → ℝ) :
    (∑ y ∈ A, ∑ z with f z = y, g z) = ∑ z with f z ∈ A, g z := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun z => f z ∈ A)
    (t := A) (g := f) (fun _ hz => (mem_filter.mp hz).2)]
  refine sum_congr rfl fun y hy => ?_
  refine sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact (and_iff_right_of_imp (fun h => h.symm ▸ hy)).symm

private theorem project_transfer (h : r ≤ q) (u : BWord) (x : ResidueGroup (q + ones u)) :
    proj (r + ones u) (btransfer u (refDensity q)) x =
      btransfer u (refDensity r) (residueReduction (Nat.add_le_add_right h (ones u)) x) := by
  have hr (z : ResidueGroup r) :
      refDensity r z = (3 : ℝ) ^ ((r : ℤ) - q) *
        ∑ y with residueReduction h y = z, refDensity q y := by
    have he := Descent.ref_proj h (z.val : ResidueGroup q)
    rw [proj_eq_fiberAvg h, fiberAvg, residueReduction_natCast, ZMod.natCast_zmod_val] at he
    exact he.symm
  have hd : r + ones u ≤ q + ones u := Nat.add_le_add_right h _
  rw [proj_eq_fiberAvg hd, fiberAvg]
  simp only [btransfer, hr, ← mul_sum]
  rw [pull_sum, pull_sum]
  simp only [mem_filter, mem_univ, true_and, map_reduction h]
  rw [show ((↑(r + ones u : ℕ) : ℤ) - ↑(q + ones u : ℕ)) = (r : ℤ) - q by omega,
    mul_left_comm]

theorem proj_bT_ref (h : r ≤ q) {u : BWord} (hu : q + ones u ≤ D) :
    proj (r + ones u) (bT D q u (refDensity q)) = bT D r u (refDensity r) := by
  have he : bT D q u (refDensity q) =
      fun x => btransfer u (refDensity q) (residueReduction hu x) := by
    funext x
    rw [bT, dif_pos hu]
  rw [he, proj_lift]
  funext y
  rw [project_transfer h, bT, dif_pos (by omega : r + ones u ≤ D),
    residueReduction_residueReduction]

theorem proj_bT_total (h : r ≤ q) (hd : q ≤ D) {u : BWord} (hu : ones u ≤ r) :
    proj r (bT D (q - ones u) u (refDensity (q - ones u))) =
      bT D (r - ones u) u (refDensity (r - ones u)) := by
  have he := proj_bT_ref (D := D) (u := u) (Nat.sub_le_sub_right h (ones u)) (by omega)
  rwa [Nat.sub_add_cancel hu] at he

end CollatzLocal.Narrow.Active
end
