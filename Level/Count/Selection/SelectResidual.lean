module

public import Level.Count.Comparison.ErrorFourier
public import CollatzPosDens.Transfer.RefDensityMean
public import CollatzPosDens.Mixing.MxDftReduction

/-!
# The clocked residual transform

The prescribed binary suffix stops at a one. Its remaining trits
are supplied independently by the reference law. When the conductor
extends past the clock, the bound for the independent tail is paid
only on the suffixes which pass the clock.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {q k r j a : ℕ} {V : Finset BWord}

noncomputable def selectClock (q k : ℕ) (V : Finset BWord) (x : ResidueGroup q) : ℝ :=
  ∑ v ∈ V, bT q k v (refDensity k) x

theorem selectClock_mean (hv : ∀ v ∈ V, k + ones v = q) :
    residueAvg q (selectClock q k V) = bmass V := by
  unfold selectClock bmass
  rw [residueAvg_sum V (fun v => bT q k v (refDensity k))]
  refine sum_congr rfl fun v h => ?_
  rw [residueAvg_bT (hv v h).le, residueAvg_refDensity, mul_one]

theorem selectClock_cap (hv : ∀ v ∈ V, k + ones v = q) (x : ResidueGroup q) :
    ‖lawFT (selectClock q k V) x‖ ≤ bmass V := by
  rw [← selectClock_mean hv, lawFT, fxDft, norm_mul, norm_inv, norm_pow, Complex.norm_ofNat,
    residueAvg_def]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le ..).trans (sum_le_sum fun y _ => ?_)
  have hn : 0 ≤ selectClock q k V y :=
    sum_nonneg fun _ _ => bT_nonneg (refDensity_nonneg k) _
  rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]

private theorem select_character (hr : r ≤ q) (v : BWord) (x : ResidueGroup q) :
    fxChar q (-(headResidue q v * (3 ^ (q - r) * x))) =
      fxChar r (-(headResidue r v * residueReduction hr x)) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = r + d := ⟨q - r, by omega⟩
  rw [Nat.add_sub_cancel_left, mul_left_comm, ← mul_neg, fxChar_three_pow_mul,
    map_neg (residueReduction hr), map_mul (residueReduction hr), residueReduction_headResidue]

private theorem select_leaf (v : BWord) (he : k + ones v = q) (hk : k ≤ q)
    (x : ResidueGroup q) :
    lawFT (bT q k v (refDensity k)) x =
      ((2 : ℂ) ^ v.length)⁻¹ * fxChar q (-(headResidue q v * x)) *
      refLawDft k (residueReduction hk (x * 2⁻¹ ^ v.length)) := by
  subst q
  rw [lawFT_bT_add, lawFT, ← refLawDft_eq_refDensity, inv_mul_cancel_left₀ (pow_ne_zero k (by norm_num : (3 : ℂ) ≠ 0))]

theorem selectClock_reduction (hk : k ≤ q) (hr : r ≤ q)
    (hv : ∀ v ∈ V, k + ones v = q) (x : ResidueGroup q) :
    lawFT (selectClock q k V) (3 ^ (q - r) * x) =
      ∑ v ∈ V, ((2 : ℂ) ^ v.length)⁻¹ *
        fxChar r (-(headResidue r v * residueReduction hr x)) *
          refLawDft k (3 ^ (q - r) * residueReduction hk (x * 2⁻¹ ^ v.length)) := by
  unfold selectClock
  rw [lawFT_sum V (fun v => bT q k v (refDensity k))]
  refine sum_congr rfl fun v h => ?_
  rw [select_leaf v (hv v h) hk, select_character hr, mul_assoc (3 ^ (q - r)) x,
    map_mul (residueReduction hk), map_pow (residueReduction hk), map_ofNat (residueReduction hk)]

private theorem select_zero_power {d n : ℕ} (h : d ≤ n) : (3 : ResidueGroup d) ^ n = 0 := by
  rw [← Nat.add_sub_of_le h, pow_add, three_pow_self_residueGroup, zero_mul]

theorem selectClock_inside (hr : k + r ≤ q)
    (hv : ∀ v ∈ V, k + ones v = q) (x : ResidueGroup q) :
    lawFT (selectClock q k V) (3 ^ (q - r) * x) =
      ∑ v ∈ V, ((2 : ℂ) ^ v.length)⁻¹ *
        fxChar r (-(headResidue r v * residueReduction (by omega : r ≤ q) x)) := by
  have hz : refLawDft k 0 = 1 := by
    have h := lawFT_zero (refDensity k)
    rw [lawFT, ← refLawDft_eq_refDensity, inv_mul_cancel_left₀ (pow_ne_zero k (by norm_num : (3 : ℂ) ≠ 0)),
      residueAvg_refDensity, Complex.ofReal_one] at h
    exact h
  rw [selectClock_reduction (by omega : k ≤ q) (by omega : r ≤ q) hv]
  simp only [select_zero_power (by omega : k ≤ q - r), zero_mul, hz, mul_one]

theorem selectClock_past {t : ℕ} (ht : t + (q - r) = k) (hk : k ≤ q) (hr : r ≤ q)
    (hv : ∀ v ∈ V, k + ones v = q) {x : ResidueGroup q} (hx : IsUnit x)
    {B : ℝ} (hb : ∀ z : ResidueGroup t, IsUnit z → ‖refLawDft t z‖ ≤ B) :
    ‖lawFT (selectClock q k V) (3 ^ (q - r) * x)‖ ≤ bmass V * B := by
  subst k
  rw [selectClock_reduction hk hr hv, bmass, sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun v _ => ?_)
  rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one, norm_inv, norm_pow, Complex.norm_ofNat,
    refLawDft_three_pow_mul]
  exact mul_le_mul_of_nonneg_left
    (hb _ (((Marked.unit_shift hx v.length).map (residueReduction hk)).map _)) (by positivity)

/-- The residual frequency vanishes when the head has already covered
the conductor. At lower counts only a primitive frequency estimate is used. -/
theorem select_after_bound (ha : 0 < a) (haq : a ≤ q) {ξ : ResidueGroup a}
    (hξ : IsUnit ξ) (T : ∀ i, ResidueGroup (q - i) → ℝ) (H : ℕ) {C : ℝ}
    (h₀ : a ≤ j → |residueAvg (q - j) (T j)| ≤ C)
    (h₁ : j < a → ∀ x : ResidueGroup (q - j), IsUnit x →
      ‖lawFT (T j) (3 ^ (q - a) * x)‖ ≤ C) :
    ‖afterHead q H T (3 ^ (q - a) * (ξ.val : ResidueGroup q)) j‖ ≤ C := by
  rcases lt_or_ge j a with h | h
  · apply afterHead_bound ha haq h.le hξ T
    rw [show q - j-(a-j) = q - a by omega]
    exact h₁ h
  rw [afterHead, mul_assoc, map_mul (residueReduction (Nat.sub_le q j)),
    map_pow, map_ofNat, select_zero_power (by omega : q - j ≤ q - a), zero_mul, lawFT_zero,
    Complex.norm_real, Real.norm_eq_abs]
  exact h₀ h

end CollatzLocal.Narrow
end
