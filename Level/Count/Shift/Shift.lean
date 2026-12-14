module

public import Level.Count.Shift.ShiftCenter
public import Level.Count.Comparison.TiltVariance
public import Level.Count.Selection.ProfileWindow

/-!
# Recombining one or two binary positions

An ordinary split uses the range bound for the tilted variance. When a
pair is farther apart than the two-bit range, the costs give the other
two locations extra room inside the extremes. The centered four-point
estimate then gives the same variance bound.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

noncomputable section
open Finset

private theorem variance_from_center {S : Finset ℕ} (hs : S.Nonempty) (z : ℕ → ℝ)
    (x k t s : ℝ) (hk : 0 < k ^ 2) (hv : 1 / 4 ≤ k ^ 2 * (1 - s ^ 2))
    (hc : (∑ q ∈ S, pdf (x + z q) * ((k * z q - t) ^ 2 - 1 / 4)) ≤ 0) :
    second S z x * mass S z x - first S z x ^ 2 ≤ (1 - s ^ 2) * mass S z x ^ 2 := by
  have h : k ^ 2 * second S z x - 2 * k * t * first S z x +
      (t ^ 2 - 1 / 4) * mass S z x ≤ 0 := by
    unfold second first mass
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine (le_of_eq ?_).trans hc
    exact sum_congr rfl fun _ _ => by ring
  apply le_of_mul_le_mul_left _ hk
  have hh := mul_nonpos_of_nonpos_of_nonneg h (mass_pos hs z x).le
  have hh' := mul_le_mul_of_nonneg_right hv (sq_nonneg (mass S z x))
  linarith only [hh, hh', sq_nonneg (k * first S z x - t * mass S z x)]

theorem digit_bound {m b d e : ℕ} (hb : b = 1 ∨ b = 2) (hd : d ≤ 661) :
    DigitBound (range (2 ^ b)) (fun i j => cost b d e i j / sigma m)
      (sigma m / sigma (m + b)) := by
  have hs : (range (2 ^ b)).Nonempty := ⟨0, mem_range.mpr (by positivity)⟩
  have hp := sigma_pos m
  refine ⟨hs, div_pos hp (sigma_pos _), ?_, ?_, ?_⟩
  · intro i _
    rw [cost_diag, zero_div]
  · intro i _ j _ k _
    rw [← add_div]
    exact div_le_div_of_nonneg_right (cost_triangle b d e i j k hd) hp.le
  intro z hz
  obtain ⟨l,hl,hmin⟩ := exists_min_image _ z hs
  obtain ⟨r,hr,hmax⟩ := exists_max_image _ z hs
  have hgap : 0 ≤ sigma m * (z r - z l) := mul_nonneg hp.le (sub_nonneg.mpr (hmin _ hr))
  rcases le_or_gt (sigma m * (z r - z l)) (Real.sqrt b) with hw | hw
  · refine variance_interval (a := z l) (b := z r) hs
      (fun q hq => ⟨hmin _ hq, hmax _ hq⟩) ?_
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    have ht := pow_le_pow_left₀ hgap hw 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow] at ht
    linarith only [ht, sigma_variance m (show b ≤ 2 by omega)]
  rcases hb with rfl | rfl
  · exfalso
    rw [Nat.cast_one, Real.sqrt_one] at hw
    have hh := (le_div_iff₀ hp).mp (hz r hr l hl)
    have h₁ : cost 1 d e r l ≤ 1 := by by_cases h : r = l <;> simp [cost, h]
    linarith only [hh, h₁, hw]
  intro x
  rw [Nat.cast_ofNat] at hw
  obtain ⟨k,t,hk,hc⟩ := wide_four_center short_variance hd hp hz hl hr hw x
  have hk' : 0 < k ^ 2 := by rw [hk]; positivity
  refine variance_from_center hs z x k t (sigma m / sigma (m + 2)) hk' ?_ hc
  rw [hk]
  have hv := sigma_variance m (b := 2) le_rfl
  rw [Nat.cast_ofNat] at hv
  linarith only [hv]

/-- The clipped successor radius is allowed even when the true change
cost exceeds the requested remainder. -/
theorem shift_step {m b d e : ℕ} {R : ℝ} {x y : ℕ → ℝ}
    (hb : b = 1 ∨ b = 2) (hd : d ≤ 661) (_he : e = 1 ∨ e = 3) (hR : 0 ≤ R)
    (hx : ∀ i ∈ range (2 ^ b), x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i ∈ range (2 ^ b), 0 ≤ y i)
    (hxy : ∀ i ∈ range (2 ^ b), ∀ j ∈ range (2 ^ b),
      shift (max 0 (R - cost b d e i j) / sigma m) (x i) ≤ y j) :
    shift (R / sigma (m + b)) ((∑ i ∈ range (2 ^ b), x i) / (2 : ℝ) ^ b) ≤
      (∑ j ∈ range (2 ^ b), y j) / (2 : ℝ) ^ b := by
  have hp := sigma_pos m
  have hw (i : ℕ) (hi : i ∈ range (2 ^ b)) (j : ℕ) (hj : j ∈ range (2 ^ b)) :
      shift (R / sigma m - cost b d e i j / sigma m) (x i) ≤ y j := by
    rw [← sub_div]
    exact (shift_le (div_le_div_of_nonneg_right (le_max_right _ _) hp.le) _).trans (hxy i hi j hj)
  have h := (digit_bound (m := m) (e := e) hb hd).compare (div_nonneg hR hp.le) hx hy hw
  have he : sigma m / sigma (m + b) * (R / sigma m) = R / sigma (m + b) := by
    have := sigma_pos (m + b)
    field_simp
  rw [he, card_range, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

end
end CollatzLocal.Narrow.Gauss
end
