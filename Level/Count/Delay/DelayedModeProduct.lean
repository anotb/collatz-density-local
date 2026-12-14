module

public import Level.Count.Delay.DelayedModeDefs
public import Level.Count.Power.PowerJets

/-!
# The coefficients of the signed packed product

The polynomial in the executable calculation has only sixteen possible
orders. Its coefficient identity and the bound on the sum of absolute
coefficients are finite integer checks. The input coordinates themselves
are arbitrary within the stated box.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Delayed.Window.Mode
open Column Diagonal Finset

def coeff (i l : ℕ) : ℤ := Orbit.signed 16 (i + 1) l

private def series (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => series f n + (B : ℤ) ^ n * f n

private theorem series_eq (f : ℕ → ℤ) (n : ℕ) :
    series f n = ∑ l ∈ range n, (B : ℤ) ^ l * f l := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, ih, sum_range_succ]

set_option maxHeartbeats 2000000 in
-- Evaluate each signed polynomial and all 272 absolute coefficients.
private theorem coeff_check :
    ∀ i < 16, series (coeff i) 17 = factor i ∧
      Orbit.acc (fun l => (coeff i l).natAbs) 17 ≤ 2 ^ 16 := by
  decide +kernel

variable {i : ℕ} {f : ℕ → ℤ}

private theorem mass (hi : i < 16) :
    (∑ l ∈ range 17, |coeff i l|) ≤ (2 : ℤ) ^ 16 := by
  have h := Int.ofNat_le.mpr (coeff_check i hi).2
  simpa only [Orbit.acc_eq, Nat.cast_sum, Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using h

def sample (f : ℕ → ℤ) (l j : ℕ) : ℤ :=
  if l ≤ j ∧ j < l + 64 then f (j - l) else 0

def convolution (f : ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∑ l ∈ range 17, sample f l j * coeff i l

theorem convolution_le (hf : ∀ j < 64, |f j| ≤ (2 ^ 51 : ℕ)) (hi : i < 16) (j : ℕ) :
    |convolution f i j| ≤ (2 ^ 67 : ℕ) := by
  unfold convolution
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ l ∈ range 17, (2 : ℤ) ^ 51 * |coeff i l| := by
      refine sum_le_sum fun l _ => ?_
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [sample]
      split
      · exact_mod_cast hf (j - l) (by omega)
      · simp
    _ = (2 : ℤ) ^ 51 * ∑ l ∈ range 17, |coeff i l| := (mul_sum ..).symm
    _ ≤ (2 : ℤ) ^ 51 * 2 ^ 16 := mul_le_mul_of_nonneg_left (mass hi) (by positivity)
    _ = _ := by norm_num

private theorem shift_sum (f : ℕ → ℤ) {l : ℕ} (hl : l < 17) :
    (∑ j ∈ range 80, (B : ℤ) ^ j * sample f l j) =
      (B : ℤ) ^ l * ∑ j ∈ range 64, (B : ℤ) ^ j * f j := by
  have h₀ : ∑ j ∈ range l, (B : ℤ) ^ j * sample f l j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [sample, ite_eq_right (fun h => (not_le.mpr (mem_range.mp hj)) h.1), mul_zero]
  have h₁ : ∑ j ∈ range (16 - l), (B : ℤ) ^ (l + 64 + j) * sample f l (l + 64 + j) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    rw [sample, ite_eq_right (by omega), mul_zero]
  rw [show 80 = l + 64 + (16 - l) by omega, sum_range_add, h₁, add_zero,
    sum_range_add, h₀, zero_add, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [sample, ite_eq_left (by omega), Nat.add_sub_cancel_left, pow_add, mul_assoc]

private theorem product (f : ℕ → ℤ) (hi : i < 16) :
    (∑ j ∈ range 80, (B : ℤ) ^ j * convolution f i j) =
      (∑ j ∈ range 64, (B : ℤ) ^ j * f j) * factor i := by
  rw [← (coeff_check i hi).1, series_eq, mul_sum]
  simp only [convolution, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  simp_rw [← mul_assoc]
  rw [← sum_mul, shift_sum f (mem_range.mp hl)]
  ring

private theorem encoded {n k : ℕ} (hf : ∀ j < n, |f j| ≤ k) :
    (vec B n (fun j => code k (f j)) : ℤ) =
      ((k * copies B n : ℕ) : ℤ) + ∑ j ∈ range n, (B : ℤ) ^ j * f j := by
  rw [copies_eq (by decide +kernel : 1 < B), vec, vec, Nat.cast_sum, Nat.cast_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, code_cast (hf j (mem_range.mp hj))]
  ring

def rounded (f : ℕ → ℤ) (i j : ℕ) : ℤ := convolution f i j / 2 ^ 16

private theorem quotient_box {v : ℤ} (hv : |v| ≤ (2 ^ 67 : ℕ)) :
    |(v / 2 ^ 16 : ℤ)| ≤ ((2 ^ 51 : ℕ) : ℤ) := by
  rw [abs_le] at hv ⊢
  omega

theorem rounded_le (hf : ∀ j < 64, |f j| ≤ (2 ^ 51 : ℕ)) (hi : i < 16) (j : ℕ) :
    |rounded f i j| ≤ (2 ^ 51 : ℕ) := by
  exact quotient_box (convolution_le hf hi j)

private theorem code_div {v : ℤ} (hv : |v| ≤ (2 ^ 67 : ℕ)) :
    code (2 ^ 67) v / 2 ^ 16 = code (2 ^ 51) (v / 2 ^ 16) := by
  apply Int.ofNat_inj.mp
  rw [Int.natCast_ediv, code_cast hv, code_cast (quotient_box hv)]
  push_cast
  omega

theorem component_eq (hf : ∀ j < 64, |f j| ≤ (2 ^ 51 : ℕ)) (hi : i < 16) :
    component (vec B 64 (fun j => code (2 ^ 51) (f j))) (factor i) =
      vec B 80 (fun j => code (2 ^ 51) (rounded f i j)) := by
  have hv (j : ℕ) (_ : j < 80) := convolution_le hf hi j
  have hr : Radix B 80 (fun j => code (2 ^ 67) (convolution f i j)) :=
    fun j hj => (code_le (hv j hj)).trans_lt (by decide +kernel)
  simp only [component, encoded hf, add_sub_cancel_left, ← product f hi]
  rw [← encoded (f := convolution f i) hv, Int.toNat_natCast,
    drop_eq (by decide : 0 < 128) (by decide : 16 ≤ 128) hr]
  exact vec_congr fun j hj => code_div (hv j hj)

end CollatzLocal.Narrow.Delayed.Window.Mode
end
