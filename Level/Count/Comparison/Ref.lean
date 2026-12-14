module

public import Level.Descent.Paths.Landing

/-!
# Second moment of the full reference density

At fixed binary time, the multiplier depends only on the count. Pair
each count with the test density after translating it by a tail sample.
The translation leaves its second moment unchanged, even for counts
below the target precision.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime CollatzLocal.Five
open CollatzLocal.Descent

variable {m H k : ℕ}

private theorem ref_scale (a : ℝ) (f : ResidueGroup m → ℝ) :
    residueAvg m (fun y => a * f y) = a * residueAvg m f := by
  rw [residueAvg_def, residueAvg_def, ← mul_sum, mul_left_comm]

private theorem ref_scale_right (a : ℝ) (f : ResidueGroup m → ℝ) :
    residueAvg m (fun y => f y * a) = residueAvg m f * a := by
  rw [residueAvg_def, residueAvg_def, ← sum_mul, mul_assoc]

private theorem full_reference (H : ℕ) : refDensity H = filled H (allWords H) := by
  have hones := fixed_words_counts (Subset.refl (allWords H)) le_rfl
  have hp := bPrefixFree_of_length (V := allWords H) (n := H) fun _ hw => mem_allWords.mp hw
  have hn : ∀ y, 0 ≤ refDensity H y - filled H (allWords H) y :=
    fun y => sub_nonneg.mpr (sum_bT_refDensity_le hp hones y)
  have he : residueAvg H (fun y => refDensity H y - filled H (allWords H) y) = 0 := by
    unfold filled
    rw [residueAvg_sub, residueAvg_refDensity, residueAvg_sum_bT_refDensity _ hones,
      mass_full, sub_self]
  rw [residueAvg_def, mul_eq_zero] at he
  have hz := he.resolve_left (by positivity)
  funext y
  exact sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun z _ => hn z)).mp hz y (mem_univ _))

private theorem ref_lift (h : m ≤ H) :
    residueAvg m (fun y => (refDensity m y) ^ 2) =
      residueAvg H (fun y => refDensity H y * refDensity m (residueReduction h y)) := by
  have he := proj_self_adjoint m (refDensity H) (proj m (refDensity H))
  rw [proj_idem] at he
  rw [← residueAvg_comp_residueReduction h]
  simpa only [Function.comp_def, ref_proj h, sq] using he

private noncomputable def tailShift (m H d : ℕ) (z : ResidueGroup (H - d)) :
    ResidueGroup m :=
  (3 : ResidueGroup m) ^ d * 2⁻¹ ^ H * z.val

private theorem word_test (w : BWord) (h : m ≤ k + ones w) (f : ResidueGroup m → ℝ)
    (g : ResidueGroup k → ℝ) :
    residueAvg (k + ones w) (fun y =>
      bT (k + ones w) k w g y * f (residueReduction h y)) =
      ((2 : ℝ) ^ w.length)⁻¹ * residueAvg k (fun z =>
        g z * f ((3 : ResidueGroup m) ^ ones w * 2⁻¹ ^ w.length * z.val + headResidue m w)) := by
  rw [← residueAvg_bT (Q := k + ones w) (k := k) (v := w) le_rfl]
  apply congrArg (residueAvg _)
  funext y
  simp only [bT, dif_pos le_rfl, residueReduction_self, btransfer]
  rw [mul_assoc, sum_mul]
  refine congrArg ((bwt w : ℝ) * ·) (sum_congr rfl fun z hz => ?_)
  rw [← (mem_filter.mp hz).2, bresMap, map_add, map_mul, map_natCast,
    residueReduction_dyadicRed, residueReduction_dyadicRed, dyadicRed_bwt, headResidue]

private theorem word_test_count (h : m ≤ H) (f : ResidueGroup m → ℝ)
    {w : BWord} (hw : w ∈ allWords H) {d : ℕ} (hd : ones w = d) :
    residueAvg H (fun y => bT H (H - ones w) w (refDensity (H - ones w)) y *
      f (residueReduction h y)) =
    ((2 : ℝ) ^ H)⁻¹ * residueAvg (H - d) (fun z =>
      refDensity (H - d) z * f (tailShift m H d z + headResidue m w)) := by
  subst d
  have hk : H - ones w + ones w = H :=
    Nat.sub_add_cancel ((ones_le_length _).trans_eq (mem_allWords.mp hw))
  have haux (k : ℕ) (he : k + ones w = H) (g : ResidueGroup k → ℝ) :
      residueAvg H (fun y => bT H k w g y * f (residueReduction h y)) =
      ((2 : ℝ) ^ H)⁻¹ * residueAvg k (fun z =>
        g z * f ((3 : ResidueGroup m) ^ ones w * 2⁻¹ ^ H * z.val + headResidue m w)) := by
    subst H
    simpa only [mem_allWords.mp hw] using word_test w h f g
  exact haux _ hk (refDensity _)

private noncomputable def countTest (m H d : ℕ) (f : ResidueGroup m → ℝ) : ℝ :=
  residueAvg (H - d) (fun z => refDensity (H - d) z *
    residueAvg m (fun x => headDensity m H (allWords H) d x * f (tailShift m H d z + x)))

private theorem count_test_eq (h : m ≤ H) (d : ℕ) (f : ResidueGroup m → ℝ) :
    (∑ w ∈ allWords H with ones w = d,
      residueAvg H (fun y => bT H (H - ones w) w (refDensity (H - ones w)) y *
        f (residueReduction h y))) = countTest m H d f := by
  let V := (allWords H).filter fun w => ones w = d
  let F (w : BWord) (z : ResidueGroup (H - d)) :=
    ((2 : ℝ) ^ H)⁻¹ * (refDensity (H - d) z * f (tailShift m H d z + headResidue m w))
  calc
    _ = ∑ w ∈ V, residueAvg (H - d) (F w) := by
      refine sum_congr rfl fun w hw => ?_
      rw [word_test_count h f (mem_filter.mp hw).1 (mem_filter.mp hw).2]
      exact (ref_scale _ _).symm
    _ = countTest m H d f := by
      rw [← residueAvg_sum, countTest]
      apply congrArg (residueAvg _)
      funext z
      rw [headDensity_avg _ _ _ _ (fun x => f (tailShift m H d z + x))]
      unfold F V
      rw [← mul_sum, ← mul_sum, div_eq_mul_inv]
      ring

private theorem ref_count_test (h : m ≤ H) :
    residueAvg m (fun y => (refDensity m y) ^ 2) =
      ∑ d ∈ range (H + 1), countTest m H d (refDensity m) := by
  have hh : ∀ w ∈ allWords H, ones w ∈ range (H + 1) := by
    intro w hw
    exact mem_range.mpr (Nat.lt_succ_of_le ((ones_le_length _).trans_eq (mem_allWords.mp hw)))
  rw [ref_lift h, full_reference H]
  simp only [filled, sum_mul]
  rw [residueAvg_sum, ← sum_fiberwise_of_maps_to (s := allWords H) (g := ones)
    (t := range (H + 1)) hh]
  exact sum_congr rfl fun d _ => count_test_eq h d _

private theorem translate_bound (a : ℝ) (t : ResidueGroup m) (g f : ResidueGroup m → ℝ) :
    2 * a * residueAvg m (fun x => g x * f (t + x)) ≤
      a ^ 2 * residueAvg m (fun x => g x ^ 2) + residueAvg m (fun x => f x ^ 2) := by
  have he : residueAvg m (fun x => f (t + x) ^ 2) = residueAvg m (fun x => f x ^ 2) := by
    rw [residueAvg_def, residueAvg_def]
    exact congrArg _ (Equiv.sum_comp (Equiv.addLeft t) (fun x => f x ^ 2))
  rw [← he, ← ref_scale, ← ref_scale, ← residueAvg_add]
  refine residueAvg_mono fun x => ?_
  linarith only [sq_nonneg (a * g x - f (t + x))]

private theorem count_test_bound (a : ℝ) (d : ℕ) (f : ResidueGroup m → ℝ) :
    2 * a * countTest m H d f ≤
      a ^ 2 * residueAvg m (fun x => headDensity m H (allWords H) d x ^ 2) +
        residueAvg m (fun x => f x ^ 2) := by
  let g := headDensity m H (allWords H) d
  let b := a ^ 2 * residueAvg m (fun x => g x ^ 2) + residueAvg m (fun x => f x ^ 2)
  calc
    _ ≤ residueAvg (H - d) (fun z => refDensity (H - d) z * b) := by
      rw [countTest, ← ref_scale]
      refine residueAvg_mono fun z => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (translate_bound a _ g f) (refDensity_nonneg _ _)
    _ = _ := by rw [ref_scale_right, residueAvg_refDensity, one_mul]

/-- At any binary time reaching the ternary precision, the energy is
bounded by the number of counts times their total collision energy. -/
theorem refDensity_sq_of_bits (h : m ≤ H) (hs : 3 ^ m ≤ 2 ^ H) :
    residueAvg m (fun y => refDensity m y ^ 2) ≤
      ((H : ℝ) + 1) * (1 + (H : ℝ) / 2) := by
  let a : ℝ := (H : ℝ) + 1
  let E := residueAvg m (fun y => refDensity m y ^ 2)
  let S := ∑ d ∈ range (H + 1),
    residueAvg m (fun x => headDensity m H (allWords H) d x ^ 2)
  have hp : 0 < a := by unfold a; positivity
  have hc : 2 * a * E ≤ a ^ 2 * S + a * E := by
    have hu := sum_le_sum (s := range (H + 1))
      (fun d _ => count_test_bound (H := H) a d (refDensity m))
    rw [← mul_sum, ← ref_count_test h, sum_add_distrib, ← mul_sum, sum_const,
      card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hu
    exact hu
  have he : E ≤ a * S := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hc]
  have ho := Kraw.boff_sum H (z := 1) zero_le_one
  norm_num [Kraw.p] at ho
  refine he.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
  refine (head_collision hs (Subset.refl (allWords H)) (range (H + 1))).trans ?_
  rw [ho]
  apply le_of_eq
  field_simp
  <;> ring

theorem refDensity_sq_quadratic (m : ℕ) :
    residueAvg m (fun y => refDensity m y ^ 2) ≤
      (2 * (m : ℝ) + 1) * (1 + (m : ℝ)) := by
  have hs : 3 ^ m ≤ 2 ^ (2 * m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  refine (refDensity_sq_of_bits (by omega) hs).trans_eq ?_
  push_cast
  ring

/-- Group the trits in fives, using eight bits per group since 243 ≤ 256. -/
theorem refDensity_sq_58 {m : ℕ} (hm : m ≤ 400000000) :
    residueAvg m (fun y => (refDensity m y) ^ 2) ≤ (2 : ℝ) ^ 58 := by
  let r := (m + 4) / 5
  have hs : 3 ^ m ≤ 2 ^ (8 * r) := by
    calc
      _ ≤ 3 ^ (5 * r) := Nat.pow_le_pow_right (by decide) (by unfold r; omega)
      _ ≤ _ := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (by decide) _
  have hl : m ≤ 8 * r := by unfold r; omega
  have hu : ((8 * r : ℕ) : ℝ) ≤ 640000000 := by
    exact_mod_cast (show 8 * r ≤ 640000000 by unfold r; omega)
  refine (refDensity_sq_of_bits hl hs).trans ?_
  calc
    _ ≤ ((640000000 : ℝ) + 1) * (1 + 640000000 / 2) := by gcongr
    _ ≤ _ := by norm_num

theorem refDensity_sq_64 {m : ℕ} (hm : m ≤ 400000000) :
    residueAvg m (fun y => (refDensity m y) ^ 2) ≤ (2 : ℝ) ^ 64 :=
  (refDensity_sq_58 hm).trans (by norm_num)

theorem refDensity_sq {m : ℕ} (hm : m ≤ 400000000) :
    residueAvg m (fun y => (refDensity m y) ^ 2) ≤ (2 : ℝ) ^ 66 :=
  (refDensity_sq_64 hm).trans (by norm_num)

end CollatzLocal.Narrow
end
