module

public import Level.Five.HeadBoundSum
public import Level.Five.MarkedStreamCore

/-!
# Exact Fourier transfer for a binary prefix

The suffix has arbitrary weights. At full precision the head shifts the
phase and reduces the character by the number of ones. Projection to a
lower conductor can be done before or after that reduction.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

variable {q k a : ℕ}

noncomputable def lawFT (g : ResidueGroup q → ℝ) (x : ResidueGroup q) : ℂ :=
  ((3 : ℂ) ^ q)⁻¹ * fxDft q (fun y => (g y : ℂ)) x

theorem lawFT_ext {f g : ResidueGroup q → ℝ}
    (h : ∀ x, lawFT f x = lawFT g x) : f = g := by
  have hz : residueAvg q (fun y => (f y - g y) ^ 2) = 0 := by
    rw [← normalized_fxDft_energy (fun y => f y - g y)]
    refine sum_eq_zero fun x _ => ?_
    rw [fxDft_sub_real, mul_sub]
    unfold lawFT at h
    rw [h, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [residueAvg_def, mul_eq_zero] at hz
  have hp := (sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (f y - g y))).mp
    (hz.resolve_left (by positivity))
  exact funext fun y => sub_eq_zero.mp (sq_eq_zero_iff.mp (hp y (mem_univ y)))

theorem lawFT_sum {ι : Type*} (V : Finset ι) (g : ι → ResidueGroup q → ℝ)
    (x : ResidueGroup q) :
    lawFT (fun y => ∑ v ∈ V, g v y) x = ∑ v ∈ V, lawFT (g v) x := by
  simp only [lawFT, fxDft, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  simp only [mul_sum]

theorem lawFT_zero (g : ResidueGroup q → ℝ) :
    lawFT g 0 = (residueAvg q g : ℂ) := by
  simp [lawFT, fxDft, residueAvg_def]

theorem lawFT_lift (hk : k ≤ q) (f : ResidueGroup q → ℝ) (g : ResidueGroup k → ℝ)
    (he : ∀ y, proj k f y = g (residueReduction hk y)) (x : ResidueGroup k) :
    lawFT f (3 ^ (q-k) * (x.val : ResidueGroup q)) = lawFT g x := by
  have hz : (3 : ResidueGroup q) ^ k * (3 ^ (q-k) * (x.val : ResidueGroup q)) = 0 := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk, three_pow_self_residueGroup, zero_mul]
  have hp := fxDft_proj hk f (3 ^ (q-k) * (x.val : ResidueGroup q))
  rw [ite_eq_left hz] at hp
  simp only [he] at hp
  have hr (y : ResidueGroup k) : residueReduction (le_refl k) y = y := by
    rw [← ZMod.natCast_zmod_val y, residueReduction_natCast]
  rw [lawFT, ← hp, fxDft_lift_pair (le_refl k) hk (fun y => (g y : ℂ)) x, lawFT]
  simp only [hr, fxDft, mul_comm x]

private theorem phase_bres (w : BWord) (z : ResidueGroup k)
    (x : ResidueGroup (k + ones w)) :
    fxChar (k + ones w) (-(x * bresMap w k z)) =
      fxChar (k + ones w) (-(headResidue (k + ones w) w * x)) *
      fxChar k (-(residueReduction (Nat.le_add_right k (ones w)) (x * 2⁻¹ ^ w.length) * z)) := by
  have he : -(x * bresMap w k z) =
      -(headResidue (k + ones w) w * x) +
        3 ^ ones w * (-((x * 2⁻¹ ^ w.length) * (z.val : ResidueGroup (k + ones w)))) := by
    rw [bresMap, dyadicRed_bwt, headResidue]
    ring
  rw [he, AddChar.map_add_eq_mul, fxChar_three_pow_mul, map_neg (residueReduction _),
    map_mul (residueReduction _), residueReduction_natCast, ZMod.natCast_zmod_val]

theorem lawFT_bT_add (w : BWord) (g : ResidueGroup k → ℝ) (x : ResidueGroup (k + ones w)) :
    lawFT (bT (k + ones w) k w g) x =
      ((2 : ℂ) ^ w.length)⁻¹ * fxChar (k + ones w) (-(headResidue (k + ones w) w * x)) *
      lawFT g (residueReduction (Nat.le_add_right k (ones w)) (x * 2⁻¹ ^ w.length)) := by
  have he (y : ResidueGroup (k + ones w)) :
      bT (k + ones w) k w g y = btransfer w g y := by
    simp only [bT, dite_eq_left le_rfl, residueReduction_self]
  have hs :
      (∑ y, (bT (k + ones w) k w g y : ℂ) * fxChar (k + ones w) (-(x * y))) =
      (bwt w : ℂ) * ∑ z, (g z : ℂ) * fxChar (k + ones w) (-(x * bresMap w k z)) := by
    rw [← sum_fiberwise univ (bresMap w k)
      (fun z => (g z : ℂ) * fxChar (k + ones w) (-(x * bresMap w k z))), mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [he, btransfer, Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, sum_mul]
    push_cast
    refine congrArg (_ * ·) (sum_congr rfl fun z hz => ?_)
    rw [(mem_filter.mp hz).2]
  rw [lawFT, fxDft, hs, lawFT, fxDft]
  simp only [phase_bres, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [bwt, pow_add]
  push_cast
  field_simp

theorem lawFT_bT (w : BWord) (hw : ones w ≤ q) (g : ResidueGroup (q - ones w) → ℝ)
    (x : ResidueGroup q) :
    lawFT (bT q (q - ones w) w g) x =
      ((2 : ℂ) ^ w.length)⁻¹ * fxChar q (-(headResidue q w * x)) *
      lawFT g (residueReduction (Nat.sub_le q (ones w)) (x * 2⁻¹ ^ w.length)) := by
  have h (k : ℕ) (he : k + ones w = q) (hk : k ≤ q) (f : ResidueGroup k → ℝ) :
      lawFT (bT q k w f) x = ((2 : ℂ) ^ w.length)⁻¹ * fxChar q (-(headResidue q w * x)) *
        lawFT f (residueReduction hk (x * 2⁻¹ ^ w.length)) := by
    subst q
    exact lawFT_bT_add w f x
  exact h _ (Nat.sub_add_cancel hw) (Nat.sub_le _ _) g

theorem lawFT_lift_any (hk : k ≤ q) (f : ResidueGroup q → ℝ) (g : ResidueGroup k → ℝ)
    (he : ∀ y, proj k f y = g (residueReduction hk y)) (x : ResidueGroup q) :
    lawFT f (3 ^ (q-k) * x) = lawFT g (residueReduction hk x) := by
  have heq : 3 ^ (q-k) * x =
      3 ^ (q-k) * ((residueReduction hk x).val : ResidueGroup q) := by
    have hz : residueReduction hk (x - ((residueReduction hk x).val : ResidueGroup q)) = 0 := by
      rw [map_sub, residueReduction_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨t, ht⟩ := (residueReduction_eq_zero_iff _ _).mp hz
    rw [← sub_eq_zero, ← mul_sub, ← ZMod.natCast_zmod_val
      (x - ((residueReduction hk x).val : ResidueGroup q)), ht]
    push_cast
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk, three_pow_self_residueGroup, zero_mul]
  rw [heq]
  exact lawFT_lift hk _ _ he _

/-- Each retained count chooses its own residual density. -/
noncomputable def headLaw (q : ℕ) (V : Finset BWord)
    (T : ∀ d, ResidueGroup (q - d) → ℝ) (x : ResidueGroup q) : ℝ :=
  ∑ w ∈ V, bT q (q - ones w) w (T (ones w)) x

variable {H m n : ℕ} {V : Finset BWord} {J : Finset ℕ}

noncomputable def afterHead (q H : ℕ) (T : ∀ d, ResidueGroup (q - d) → ℝ)
    (x : ResidueGroup q) (d : ℕ) : ℂ :=
  lawFT (T d) (residueReduction (Nat.sub_le q d) (x * 2⁻¹ ^ H))

theorem headLaw_group (hV : V ⊆ allWords H) (hJ : ∀ w ∈ V, ones w ∈ J)
    (hQ : ∀ d ∈ J, d ≤ q) (T : ∀ d, ResidueGroup (q - d) → ℝ)
    (ha : a ≤ q) (ξ : ResidueGroup a) :
    lawFT (headLaw q V T) (3 ^ (q-a) * (ξ.val : ResidueGroup q)) =
      ∑ d ∈ J, (((2 : ℂ) ^ H)⁻¹ *
        ∑ w ∈ V with ones w = d, fxChar a (-(headResidue a w * ξ))) *
        afterHead q H T (3 ^ (q-a) * (ξ.val : ResidueGroup q)) d := by
  unfold headLaw
  rw [lawFT_sum V (fun w => bT q (q - ones w) w (T (ones w))),
    ← sum_fiberwise_of_maps_to (s := V) (g := ones) (t := J) hJ]
  refine sum_congr rfl fun d hd => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  obtain ⟨hwV, rfl⟩ := mem_filter.mp hw
  rw [lawFT_bT w (hQ _ hd), mem_allWords.mp (hV hwV),
    mul_comm (headResidue q w), fxChar_lift ha, residueReduction_headResidue, afterHead]

theorem afterHead_bound {d : ℕ} (ha : 0 < a) (haq : a ≤ q)
    (hda : d ≤ a) {ξ : ResidueGroup a} (hξ : IsUnit ξ)
    (T : ∀ d, ResidueGroup (q - d) → ℝ) {C : ℝ}
    (h : ∀ x : ResidueGroup (q - d), IsUnit x →
      ‖lawFT (T d) (3 ^ ((q - d)-(a-d)) * x)‖ ≤ C) :
    ‖afterHead q H T (3 ^ (q-a) * (ξ.val : ResidueGroup q)) d‖ ≤ C := by
  have hval : (ξ.val : ResidueGroup q).val = ξ.val :=
    ZMod.val_natCast_of_lt ((val_lt_three_pow ξ).trans_le (Nat.pow_le_pow_right (by decide) haq))
  have hu : IsUnit (ξ.val : ResidueGroup q) := by
    rw [← isResidueUnit_iff_isUnit (ha.trans_le haq), isResidueUnit_iff, hval]
    exact isResidueUnit_iff.mp ((isResidueUnit_iff_isUnit ha ξ).mpr hξ)
  unfold afterHead
  rw [mul_assoc, map_mul, map_pow, map_ofNat,
    show q-a = (q-d)-(a-d) by omega]
  exact h _ ((Marked.unit_shift hu H).map _)

end CollatzLocal.Narrow
end
