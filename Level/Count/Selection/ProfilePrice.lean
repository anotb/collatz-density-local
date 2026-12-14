module

public import Level.Count.Selection.ProfileGeometry
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direction bounds in integer units

The scale at widths up to 9000 has square at most (m+23)/4.
For the high windows we use the smaller corrections 13 and 15.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open LiftReplay

private theorem log_price (m k : ℕ)
    (h : ((m : ℝ) + 1) ^ 2 ≤ (27 / 10 : ℝ) ^ k) :
    4 * sigma m ^ 2 ≤ (m : ℝ) + 4 + k := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hl : Real.log (((m : ℝ) + 1) ^ 2) ≤ k := by
    apply (Real.log_le_iff_le_exp (by positivity)).2
    refine h.trans ?_
    have hk := pow_le_pow_left₀ (by norm_num) he k
    rwa [← Real.exp_nat_mul, mul_one] at hk
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  rw [sigma_sq]
  linarith only [hl]

theorem sigma_low {m : ℕ} (hm : m ≤ 9000) :
    4 * sigma m ^ 2 ≤ (m : ℝ) + 23 := by
  have hu : (m : ℝ) + 1 ≤ 9001 := by exact_mod_cast (show m + 1 ≤ 9001 by omega)
  have hp := log_price m 19 ((pow_le_pow_left₀ (by positivity) hu 2).trans (by norm_num))
  norm_num at hp
  linarith only [hp]

def highScale (p : Profile) := if p.wide = 0 then 77 else 207

theorem sigma_short (p : Profile) : 4 * sigma (highWidth p) ^ 2 ≤ (highScale p : ℝ) := by
  unfold highWidth highScale
  split
  · norm_num
    have h := log_price 64 9 (by norm_num)
    norm_num at h
    exact h
  · norm_num
    have h := log_price 192 11 (by norm_num)
    norm_num at h
    exact h

theorem cauchy_two (x y a b : ℝ) :
    (x * a + y * b) ^ 2 ≤ (x ^ 2 + y ^ 2) * (a ^ 2 + b ^ 2) := by
  linarith only [sq_nonneg (x * b - y * a)]

theorem cauchy_split {a b c : ℝ} {u v : ℕ} (hc : 0 ≤ c) (hab : a ^ 2 + b ^ 2 ≤ c ^ 2) :
    500 * a * Real.sqrt (u : ℝ) + 500 * b * Real.sqrt (v : ℝ) ≤
      500 * c * Real.sqrt (↑(u + v) : ℝ) := by
  have hh := cauchy_two a b (Real.sqrt (u : ℝ)) (Real.sqrt (v : ℝ))
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (500 * c), Real.sq_sqrt (by positivity), Nat.cast_add]
  linarith only [hh, mul_le_mul_of_nonneg_right hab (by positivity : 0 ≤ (u : ℝ) + v)]

open Finset

theorem cauchy_prefix {x : ℕ → ℕ} {g : ℕ} {w : ℕ → ℝ} {c : ℝ}
    (hx0 : x 0 = 0) (hx : ∀ i, 1 ≤ i → i ≤ g → x (i-1) ≤ x i) (hc : 0 ≤ c)
    (hw : (∑ k ∈ range g, w (k+1) ^ 2) ≤ c ^ 2) {i : ℕ} (hi : i ≤ g) :
    (∑ k ∈ range i, 500 * w (k+1) * Real.sqrt (↑(x (k+1) - x k + 23) : ℝ)) ≤
      500 * c * Real.sqrt (↑(x i + 23*i) : ℝ) := by
  let f (k : ℕ) := w (k+1)
  let t (k : ℕ) := x (k+1) - x k + 23
  have hsum : (∑ k ∈ range i, t k) = x i + 23*i := by
    induction i with
    | zero => simp [hx0]
    | succ i ih =>
      rw [sum_range_succ, ih (by omega)]
      have h := hx (i+1) (by omega) hi
      unfold t
      simp only [Nat.add_sub_cancel] at h
      omega
  have hf : (∑ k ∈ range i, f k ^ 2) ≤ c ^ 2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hi) (fun _ _ _ => sq_nonneg _)) hw
  have hs := Real.sum_mul_le_sqrt_mul_sqrt (range i) f (fun k => Real.sqrt (t k : ℝ))
  simp only [Real.sq_sqrt (Nat.cast_nonneg _), ← Nat.cast_sum, hsum] at hs
  have hb := (Real.sqrt_le_sqrt hf).trans_eq (Real.sqrt_sq hc)
  simp only [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (hs.trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))) (by norm_num)

theorem sigma_product {x y u : ℝ} {W : ℕ} (hu : 0 ≤ u)
    (hxy : x ^ 2 + y ^ 2 ≤ u ^ 2) {a b : ℝ}
    (hab : 4 * (a ^ 2 + b ^ 2) ≤ W) :
    1000 * x * a + 1000 * y * b ≤ 500 * u * Real.sqrt (W : ℝ) := by
  have hh := mul_le_mul hxy hab (by positivity) (sq_nonneg u)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (500 * u), Real.sq_sqrt (by positivity)]
  linarith only [hh, cauchy_two x y a b]

theorem sigma_single {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : m ≤ 9000) :
    1000 * x * sigma m ≤ 500 * x * Real.sqrt (↑(m + 23) : ℝ) := by
  have h : 4 * (sigma m ^ 2 + (0 : ℝ) ^ 2) ≤ (↑(m+23) : ℝ) := by
    simpa using sigma_low hm
  simpa using sigma_product (x := x) (y := 0) hx (by simp) h

end CollatzLocal.Narrow.Gauss
end
