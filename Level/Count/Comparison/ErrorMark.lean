module

public import Level.Count.Comparison.ErrorFourier
public import Level.Count.Comparison.ActiveDefs
import Level.Five.ClassWordCode

/-!
# A binary cut for the marked geometric law

A head with fewer ones than the requested count leaves a full marked
geometric continuation. If the head is already complete the time mark
is frozen. Its trit value is then the whole head offset because later
digits have zero coefficient. The omitted terms are positive and their
mass is at most the fair probability of the omitted heads.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Five.Marked Active

variable {q H S : ℕ} {F : ℕ → ℝ} {V : Finset BWord}

theorem timeMark_bounded (S : ℕ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 1) :
    Bounded (fun n => (F (S+n) : ℂ)) := by
  intro n
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF _).1]
  exact (hF _).2

theorem suffixLaw_fourier (S : ℕ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (x : ResidueGroup q) :
    lawFT (suffixLaw q S F) x = dft q x (fun n => (F (S+n) : ℂ)) := by
  let r : {w : Word | w.length = q} → ResidueGroup q :=
    fun w => dyadicRed q ⟨off w.1, off_mem_dyadicRationals w.1⟩
  have hterm (y : ResidueGroup q) :
      ((3 : ℂ) ^ q)⁻¹ * ((suffixLaw q S F y : ℂ) * fxChar q (-(x * y))) =
      ∑' w : {w : Word | w.length = q},
        if r w = y then term q x (fun n => (F (S+n) : ℂ)) w.1 else 0 := by
    rw [suffixLaw, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, mul_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero q (by norm_num : (3 : ℂ) ≠ 0)), Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun w => ?_
    by_cases h : r w = y
    · subst y
      simp only [r, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
        Complex.ofReal_ofNat, term, mul_comm x]
      ring
    · change dyadicRed q ⟨off w.1, off_mem_dyadicRationals w.1⟩ ≠ y at h
      simp only [r, h, ↓reduceIte, zero_mul, Complex.ofReal_zero]
  rw [lawFT, fxDft, mul_sum, sum_congr rfl fun y _ => hterm y, ← Summable.tsum_finsetSum]
  · refine tsum_congr fun w => ?_
    rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  · intro y _
    refine Summable.of_norm_bounded ((timeMark_bounded S hF).summable_norm q q x) fun w => ?_
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _

private theorem residue_num (q : ℕ) (w : BWord) :
    headResidue q w = (Binary.num w : ResidueGroup q) * 2⁻¹ ^ w.length := by
  have hn : Binary.num w = FourRoute.classNum w := by
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [Binary.num, FourRoute.classNum, ih]
  have h : boff w * 2 ^ w.length = ((FourRoute.classNum w : ℤ) : ℚ) := by
    rw [Int.cast_natCast, FourRoute.classNum_eq]
  rw [headResidue, dyadicRed_boff q w h, Int.cast_natCast, hn]

/-- This includes the fair weight of the head. -/
noncomputable def markedLeaf (q S : ℕ) (F : ℕ → ℝ) (w : BWord) (x : ResidueGroup q) : ℝ :=
  if ones w < q then
    bT q (q - ones w) w (suffixLaw (q - ones w) (S+w.length) F) x
  else if headResidue q w = x then
    (3 : ℝ) ^ q * (((2 : ℝ) ^ w.length)⁻¹ * F (S + stop q w)) else 0

theorem markedLeaf_fourier (S : ℕ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (w : BWord)
    (x : ResidueGroup q) :
    lawFT (markedLeaf q S F w) x =
      ((2 : ℂ) ^ w.length)⁻¹ * branch q q x (fun n => (F (S+n) : ℂ)) w := by
  by_cases hw : ones w < q
  · have h : markedLeaf q S F w =
        bT q (q - ones w) w (suffixLaw (q - ones w) (S+w.length) F) := by
      funext y
      exact ite_eq_left hw
    rw [h, lawFT_bT w hw.le, suffixLaw_fourier _ hF, branch_lt _ _ hw, residue_num]
    have hp : (Binary.num w : ResidueGroup q) * 2⁻¹ ^ w.length * x =
        x * (Binary.num w : ResidueGroup q) * 2⁻¹ ^ w.length := by ring
    rw [hp, mul_assoc]
    refine congrArg (((2 : ℂ) ^ w.length)⁻¹ * ·) (congrArg (_ * ·) ?_)
    change _ = continuation q w.length (ones w) x (fun n => (F (S+n) : ℂ))
    rw [continuation_eq hw.le]
    unfold Marked.shift
    simp only [Nat.add_assoc]
  · rw [branch_finished _ _ (by rw [three_pow_self_residueGroup, zero_mul]) (le_of_not_gt hw)]
    unfold lawFT fxDft markedLeaf
    simp only [hw, ↓reduceIte, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul,
      zero_mul, sum_ite_eq, mem_univ, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat, mul_comm x]
    field_simp

theorem markedLeaf_nonneg (S : ℕ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 1)
    (w : BWord) (x : ResidueGroup q) : 0 ≤ markedLeaf q S F w x := by
  unfold markedLeaf
  split
  · refine bT_nonneg (fun y => ?_) x
    exact mul_nonneg (by positivity) (tsum_nonneg fun v => mul_nonneg
      (by split <;> positivity) (hF _).1)
  · split
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hF _).1)
    · exact le_rfl

theorem markedLeaf_mass (q S : ℕ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (w : BWord) :
    residueAvg q (markedLeaf q S F w) ≤ ((2 : ℝ) ^ w.length)⁻¹ := by
  have h := congrArg norm (markedLeaf_fourier S hF w (0 : ResidueGroup q))
  rw [lawFT_zero, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, norm_pow,
    Complex.norm_ofNat] at h
  exact ((le_abs_self _).trans_eq h).trans (mul_le_of_le_one_right (by positivity)
    ((timeMark_bounded S hF).norm_branch_le_one q q _ w))

theorem markedLeaf_all (q H S : ℕ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 1) :
    suffixLaw q S F = fun x => ∑ w ∈ allWords H, markedLeaf q S F w x := by
  refine lawFT_ext fun x => ?_
  rw [suffixLaw_fourier S hF, lawFT_sum (allWords H) (markedLeaf q S F)]
  simp only [markedLeaf_fourier S hF]
  rw [sum_congr rfl (fun w hw => by rw [mem_allWords.mp hw]), ← mul_sum,
    ← cut q H x (timeMark_bounded S hF), inv_mul_cancel_left₀ (pow_ne_zero H (by norm_num : (2 : ℂ) ≠ 0))]

theorem markedLeaf_loss (S : ℕ) (hF : ∀ i, 0 ≤ F i ∧ F i ≤ 1)
    (hv : V ⊆ allWords H) (hc : ∀ w ∈ V, ones w < q) :
    residueAvg q (fun x => |suffixLaw q S F x -
        headLaw q V (fun d => suffixLaw (q-d) (S+H) F) x|) ≤
      bmass (allWords H \ V) := by
  have he (x : ResidueGroup q) :
      |suffixLaw q S F x - headLaw q V (fun d => suffixLaw (q-d) (S+H) F) x| =
        ∑ w ∈ allWords H \ V, markedLeaf q S F w x := by
    have hh : headLaw q V (fun d => suffixLaw (q-d) (S+H) F) x =
        ∑ w ∈ V, markedLeaf q S F w x := by
      refine sum_congr rfl fun w hw => ?_
      rw [markedLeaf, ite_eq_left (hc w hw), mem_allWords.mp (hv hw)]
    rw [hh, markedLeaf_all q H S hF, ← sum_sdiff_eq_sub hv]
    exact abs_of_nonneg (sum_nonneg fun w _ => markedLeaf_nonneg S hF w x)
  simp only [he]
  rw [residueAvg_sum _ (markedLeaf q S F)]
  exact sum_le_sum fun w _ => markedLeaf_mass q S hF w

end CollatzLocal.Narrow
end
