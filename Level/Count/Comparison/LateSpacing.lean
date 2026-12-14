module

public import Level.Five.ParentTest

/-!
# A translated interval for the parent histogram

At fixed duration and count the spacing argument of `class_sum_le` depends
only on the width of the offset interval. Its position can be arbitrary.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

theorem strip_sum_le {Q S d t : ℕ} (ht : 1 ≤ t) {b A' : ℝ} (hA' : 0 ≤ A') (A : Finset BWord)
    (hA : ∀ w ∈ A, w.length = S ∧ ones w = d ∧ b ≤ (boff w : ℝ) ∧ (boff w : ℝ) ≤ b + A') (f : ResidueGroup Q → ℝ) :
    ∑ w ∈ A, (if BValid (t : ℚ) w then (bwt w : ℝ) * |f ((bsrc w t).num : ResidueGroup Q)|
      else 0) ≤ (A' + 3 ^ (Q + d) / 2 ^ S) * residueAvg Q (fun y => |f y|) := by
  set c : ℝ := 3 ^ d / 2 ^ S with hc
  have hc0 : 0 < c := by positivity
  set Af := A.filter (fun w => BValid (t : ℚ) w) with hAf
  have hnum : ∀ w ∈ Af, bsrc w t = ((bsrc w t).num : ℚ) := fun w hw =>
    ((Rat.den_eq_one_iff _).1 (mem_filter.1 hw).2).symm
  have hbwt : ∀ w ∈ A, (bwt w : ℝ) = c := by
    intro w hw
    obtain ⟨h1, h2, -⟩ := hA w hw
    simp [bwt, h1, h2, hc]
  have hreal : ∀ w ∈ Af, (t : ℝ) = c * ((bsrc w t).num : ℝ) + (boff w : ℝ) := by
    intro w hw
    have h := affine_identity w t
    rw [hnum w hw] at h
    have h' := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at h'
    rw [hbwt w (mem_filter.1 hw).1] at h'
    exact h'
  have e1 : ∑ w ∈ A, (if BValid (t : ℚ) w then (bwt w : ℝ) * |f ((bsrc w t).num : ResidueGroup Q)|
      else 0) = c * ∑ w ∈ Af, |f ((bsrc w t).num : ResidueGroup Q)| := by
    rw [← sum_filter, mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [hbwt w (mem_filter.1 hw).1]
  have hnat : ∀ w ∈ Af, bsrc w t = (((bsrc w t).num.toNat : ℕ) : ℚ) := by
    intro w hw
    have hpos := bsrc_pos_of_valid (n := (t : ℤ)) (v := w) (by omega)
      (by simpa using (mem_filter.1 hw).2)
    push_cast at hpos
    have h0 : 0 ≤ (bsrc w t).num := (Rat.num_pos.2 hpos).le
    rw [hnum w hw]
    exact_mod_cast (Int.toNat_of_nonneg h0).symm
  have hinj : Set.InjOn (fun w => (bsrc w t).num) Af := by
    intro w hw w' hw' h
    have h' : (bsrc w t).num = (bsrc w' t).num := h
    have hu := hnat w hw
    have hv := hnat w' hw'
    rw [h'] at hu
    exact eq_of_bsrc_eq ht (by rw [(hA w (mem_filter.1 hw).1).1, (hA w' (mem_filter.1 hw').1).1])
      hu hv
  rw [e1, ← sum_image (f := fun s : ℤ => |f (s : ResidueGroup Q)|) hinj]
  have hΛ : 0 ≤ A' / c := by positivity
  have hS' : ∀ s ∈ Af.image (fun w => (bsrc w t).num), ((t : ℝ) - (b + A')) / c ≤ s ∧
      (s : ℝ) ≤ ((t : ℝ) - (b + A')) / c + A' / c := by
    intro s hs
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hs
    have hr := hreal w hw
    obtain ⟨hb0,hbA⟩ := (hA w (mem_filter.1 hw).1).2.2
    have hs_eq : (((bsrc w t).num : ℤ) : ℝ) = ((t : ℝ) - boff w) / c := by
      rw [eq_div_iff hc0.ne']
      linarith
    rw [hs_eq, ← add_div]
    constructor
    · exact (div_le_div_iff_of_pos_right hc0).2 (by linarith)
    · exact (div_le_div_iff_of_pos_right hc0).2 (by linarith)
  calc c * ∑ s ∈ Af.image (fun w => (bsrc w t).num), |f (s : ResidueGroup Q)|
      ≤ c * ((A' / c / 3 ^ Q + 1) * ∑ y, |f y|) :=
        mul_le_mul_of_nonneg_left (sum_abs_le_histogram _ hΛ hS' f) hc0.le
    _ = (A' + 3 ^ (Q + d) / 2 ^ S) * residueAvg Q (fun y => |f y|) := by
        rw [residueAvg, zpow_neg, zpow_natCast, hc, pow_add]
        field_simp

theorem strip_spaced {t S d q : ℕ} {b a K : ℝ} {W : Finset BWord} (ht : 1 ≤ t)
    (ha : 0 ≤ a)
    (hw : ∀ w ∈ W, w.length = S ∧ ones w = d ∧
      b ≤ (boff w : ℝ) ∧ (boff w : ℝ) ≤ b + a)
    (hk : a + 3 ^ (q + d) / 2 ^ S ≤ K) : Spaced q K t W := by
  intro g
  unfold weigh
  simp only [rawTerm, ite_mul, zero_mul]
  refine (strip_sum_le ht ha _ hw g).trans (mul_le_mul_of_nonneg_right hk ?_)
  rw [residueAvg_def]
  positivity

end CollatzLocal.Narrow
end
