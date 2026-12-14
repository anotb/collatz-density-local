module

public import Level.Five.PrefixMarkSlice

/-!
# Finite test for the small marked depths

Up to a chosen total the exact slices reduce to finite packets. The
remaining probability is bounded by the fair binomial mass with too
few ones to have finished by the cutoff.
-/

@[expose] public section
namespace CollatzLocal.Five.Marked
open Finset CollatzPosDens CollatzLocal.Binary ComplexConjugate

/-- Retain only totals strictly greater than `N`. -/
def late (N : ℕ) (f : ℕ → ℂ) (n : ℕ) : ℂ := if n ≤ N then 0 else f n

theorem Bounded.late {f : ℕ → ℂ} (hf : Bounded f) (N : ℕ) : Bounded (late N f) := by
  intro n
  unfold Marked.late
  split
  · simp
  · exact hf n

theorem split_total (s N : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    dft s x f = (∑ n ∈ range (N + 1), slice s x n * f n) + dft s x (late N f) := by
  have h := slice_series s x hf
  have h' := slice_series s x (hf.late N)
  have hz : ∑ n ∈ range (N + 1), slice s x n * late N f n = 0 := by
    refine sum_eq_zero fun n hn => ?_
    rw [late, ite_eq_left (mem_range_succ_iff.mp hn), mul_zero]
  rw [← h.tsum_eq, ← h'.tsum_eq, ← h.summable.sum_add_tsum_nat_add (N + 1),
    ← h'.summable.sum_add_tsum_nat_add (N + 1), hz, zero_add]
  congr 1
  refine tsum_congr fun n => ?_
  rw [late, ite_eq_right (by omega)]

/-- The tail charge is independent of the character and the mark. -/
theorem norm_late_le (s N : ℕ) (x : ResidueGroup s) {f : ℕ → ℂ} (hf : Bounded f) :
    ‖dft s x (late N f)‖ ≤ (∑ j ∈ range s, (N.choose j : ℝ)) / 2 ^ N := by
  have h := congrArg norm (core_grouped s s N x (hf.late N))
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at h
  rw [le_div_iff₀ (by positivity), mul_comm, dft, h]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (N + 1), if j < s then (N.choose j : ℝ) else 0 := by
      refine sum_le_sum fun j _ => ?_
      split
      · exact (hf.late N).norm_fiber_le ..
      · next hj =>
        rw [fiber_vanish (t := N) (f := late N f) x (le_of_not_gt hj)
          (fun _ hn => ite_eq_left hn), norm_zero]
    _ ≤ _ := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hj => mem_range.mpr (mem_filter.mp hj).2)
        (fun _ _ _ => Nat.cast_nonneg _)

/-- Finite part of the marked estimate at depth `d + 1`. -/
noncomputable def packetSum (d N : ℕ) (x : ResidueGroup (d + 1)) : ℝ :=
  ∑ k ∈ range N, ‖packet (d + 1) k d x‖ / 2 ^ (k + 1)

theorem packetSum_neg (d N : ℕ) (x : ResidueGroup (d + 1)) :
    packetSum d N (-x) = packetSum d N x := by
  have he (k : ℕ) : packet (d + 1) k d (-x) = conj (packet (d + 1) k d x) := by
    rw [packet, packet, map_sum]
    refine sum_congr rfl fun _ _ => ?_
    rw [← AddChar.map_neg_eq_conj, neg_mul, neg_mul]
  simp only [packetSum, he, Complex.norm_conj]

/-- Only positive centered representatives prime to three need a numerical check. -/
theorem packetSum_centered {d N : ℕ} {C : ℝ}
    (h : ∀ a : ℕ, 0 < a → 2 * a < 3 ^ (d + 1) → ¬ 3 ∣ a →
      packetSum d N (a : ResidueGroup (d + 1)) ≤ C)
    (x : ResidueGroup (d + 1)) (hx : IsUnit x) : packetSum d N x ≤ C := by
  have half (y : ResidueGroup (d + 1)) (hy : IsUnit y) (hhalf : 2 * y.val < 3 ^ (d + 1)) :
      packetSum d N y ≤ C := by
    have hu : ¬ 3 ∣ y.val := (isResidueUnit_iff_isUnit (by omega) y).mpr hy
    have hp : 0 < y.val := Nat.pos_of_ne_zero fun he => hu (he.symm ▸ dvd_zero _)
    simpa only [ZMod.natCast_zmod_val] using h _ hp hhalf hu
  by_cases hlt : 2 * x.val < 3 ^ (d + 1)
  · exact half x hx hlt
  rw [← packetSum_neg]
  apply half _ hx.neg
  have hu : ¬ 3 ∣ x.val := (isResidueUnit_iff_isUnit (by omega) x).mpr hx
  have : NeZero x := ⟨fun he => hu (by simp [he])⟩
  rw [ZMod.val_neg_of_ne_zero]
  obtain ⟨a, ha⟩ := (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow (n := d + 1)
  omega

theorem finite_bound (d N : ℕ) (x : ResidueGroup (d + 1)) {f : ℕ → ℂ} (hf : Bounded f) :
    ‖dft (d + 1) x f‖ ≤ packetSum d N x +
      ((∑ j ∈ range (d + 1), N.choose j : ℕ) : ℝ) / 2 ^ N := by
  rw [split_total _ N x hf, Nat.cast_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_late_le _ N x hf))
  rw [sum_range_succ', slice_zero, zero_mul, add_zero, packetSum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hf _)).trans_eq (norm_slice_succ d k x)

/-- The three small-depth bounds follow from the finite rotation estimates
with room for the rounding allowance and the exact uncompleted masses. -/
theorem small_bounds
    (h2 : ∀ x : ResidueGroup 2, IsUnit x →
      packetSum 1 20 x ≤ 39161308238 / 60000000000 + 0.0002)
    (h3 : ∀ x : ResidueGroup 3, IsUnit x →
      packetSum 2 20 x ≤ 26934133291 / 60000000000 + 0.0002)
    (h4 : ∀ x : ResidueGroup 4, IsUnit x →
      packetSum 3 20 x ≤ 17851325431 / 60000000000 + 0.0002) :
    Bound 2 0.66 ∧ Bound 3 0.45 ∧ Bound 4 0.30 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx f hf
    refine ((finite_bound 1 20 x hf).trans (add_le_add_left (h2 x hx) _)).trans ?_
    rw [show ∑ j ∈ range (1 + 1), (20 : ℕ).choose j = 21 by decide +kernel]
    norm_num
  · intro x hx f hf
    refine ((finite_bound 2 20 x hf).trans (add_le_add_left (h3 x hx) _)).trans ?_
    rw [show ∑ j ∈ range (2 + 1), (20 : ℕ).choose j = 211 by decide +kernel]
    norm_num
  · intro x hx f hf
    refine ((finite_bound 3 20 x hf).trans (add_le_add_left (h4 x hx) _)).trans ?_
    rw [show ∑ j ∈ range (3 + 1), (20 : ℕ).choose j = 1351 by decide +kernel]
    norm_num

end CollatzLocal.Five.Marked
end
