module

public import Level.Count.Arc.ArcBase

/-!
# A clock interval of 136 times

The geometric time transform has modulus `1 / ‖2-z‖`. The same
denominator determines the completed-row price. On the complementary
arc the sum of 136 consecutive powers has norm at most eight.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens
open scoped ComplexConjugate
noncomputable section

variable {z : ℂ}

def waitChar (h : ℕ) (z : ℂ) : ℂ := (z / (2-z)) ^ h

def windowChar (m : ℕ) (z : ℂ) : ℂ := ∑ i ∈ range 136, z ^ (m+i)

theorem two_sub_ne (hz : ‖z‖ = 1) : 2-z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, Complex.norm_ofNat] at hz
  norm_num at hz

theorem waitChar_eq (hz : ‖z‖ = 1) (h : ℕ) : clock z h 0 = waitChar h z := by
  induction h with
  | zero => simp [clock, Five.Marked.dft, waitChar]
  | succ h ih =>
    have he := future_step hz (0 : ResidueGroup (h+1)) 0 0
    rw [future_first, future_before _ _ _ _ (by omega),
      future_before _ _ _ _ (by omega)] at he
    simp [Five.Residual.turn] at he
    have h1 : (2-z) * clock z (h+1) 0 = z * clock z h 0 := by
      linear_combination he
    rw [ih] at h1
    apply mul_left_cancel₀ (two_sub_ne hz)
    rw [h1, waitChar, waitChar, pow_succ']
    have hn := two_sub_ne hz
    field_simp

theorem waitChar_norm (hz : ‖z‖ = 1) (h : ℕ) :
    ‖waitChar h z‖ = (1 / ‖2-z‖)^h := by
  rw [waitChar, norm_pow, norm_div, hz]

theorem windowChar_norm (hz : ‖z‖ = 1) (hc : 17 / 16 < ‖2-z‖) (m : ℕ) :
    ‖windowChar m z‖ ≤ 8 := by
  have hu : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hs : ‖(2 : ℂ) - z‖ ^ 2 = 1 + 2 * ‖z - 1‖ ^ 2 := by
    rw [show (2 : ℂ) = 1+1 by norm_num]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.add_re, Complex.add_im]
    nlinarith only [hu]
  have hd : 1/4 ≤ ‖z - 1‖ := by
    nlinarith only [hc, hs, norm_nonneg (z-1)]
  have he : windowChar m z * (z-1) = z^m * (z^136-1) := by
    rw [windowChar]
    simp_rw [pow_add, ← mul_sum, mul_assoc, geom_sum_mul]
  have hh : ‖windowChar m z‖ * ‖z-1‖ ≤ 2 := by
    rw [← norm_mul, he, norm_mul, norm_pow, hz, one_pow, one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz, one_pow, norm_one]
    norm_num
  nlinarith only [hd, hh, norm_nonneg (windowChar m z)]

theorem arc_pointwise {A C M : ℝ} {h : ℕ} (hh : 16 ≤ h) (hz : ‖z‖ = 1)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hM : A ≤ M) (hv : ‖2-z‖ ≤ 17/16 → A ≤ C)
    (m : ℕ) :
    A * ‖waitChar h z‖ * ‖windowChar m z‖ ≤
      C * (‖waitChar h z‖ * ‖windowChar m z‖) +
      (M * 8 * (100/106 : ℝ)^(h-16)) * ‖waitChar 8 z‖^2 := by
  have hm := hA.trans hM
  rcases le_or_gt ‖2-z‖ (17/16) with hc | hc
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (hv hc) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  have hp : 1 / ‖2-z‖ ≤ 100 / 106 := by
    rw [div_le_iff₀ (by linarith : 0 < ‖2-z‖)]
    linarith only [hc]
  have ht := windowChar_norm hz hc m
  rw [waitChar_norm hz, waitChar_norm hz, ← pow_mul,
    show 8 * 2 = 16 by decide]
  have hh' : (1 / ‖2-z‖)^h = (1 / ‖2-z‖)^(h-16) * (1 / ‖2-z‖)^16 := by
    rw [← pow_add, Nat.sub_add_cancel hh]
  rw [hh']
  refine le_trans (b := M * ((100 / 106 : ℝ)^(h-16) * (1 / ‖2-z‖)^16) * 8) ?_
    (le_of_eq (by ring))
  gcongr

end
end CollatzLocal.Narrow
end
