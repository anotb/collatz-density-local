module

public import Level.Count.Arc.ArcSparse
public import Level.Count.Arc.ArcBinomial

/-!
# The 81 skip positions for the 176-depth clock comparison

The step size is 1, 3, 9 or 17. The first larger steps use a slope of
1.075. In the two final ranges even the smallest remaining depth lies
above the change of slope and we can use 1.03.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset
noncomputable section

private theorem seed_tail {d : ℕ} (hd : 16 ≤ d) : localSeed d = 69390 := by
  unfold localSeed
  split <;> omega

private theorem weight_step {d : ℕ} {q : ℝ} (hd : 25 ≤ d)
    (hq : 1.03 ≤ q) (he : d < 81 → 1.075 ≤ q) :
    localWeight (d+1+4) ≤ q * localWeight (d+4) := by
  rw [localWeight, localWeight, seed_tail (by omega), seed_tail (by omega)]
  rcases lt_or_ge d 81 with h | h
  · rw [min_eq_left (by omega : d+1+4 ≤ 85), min_eq_left (by omega : d+4 ≤ 85),
      Nat.sub_eq_zero_of_le (by omega : d+1+4 ≤ 85),
      Nat.sub_eq_zero_of_le (by omega : d+4 ≤ 85),
      show d+1+4-16 = d+4-16+1 by omega, pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (he h) (by positivity))
    exact le_of_eq (by ring)
  rw [min_eq_right (by omega : 85 ≤ d+1+4), min_eq_right (by omega : 85 ≤ d+4),
    show d+1+4-85 = d+4-85+1 by omega, pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
  exact le_of_eq (by ring)

private theorem quotient_step {x y a b q : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (hyx : y ≤ q * x) (hba : b ≤ a) :
    5.65 / x / a ≤ q * (5.65 / y / b) := by
  have h := mul_le_mul hyx hba hb.le (hy.le.trans hyx)
  field_simp
  linarith only [h]

theorem steep_step {d : ℕ} {q : ℝ} (hd : 25 ≤ d) (ht : d < 176)
    (hq : 1.03 ≤ q) (he : d < 81 → 1.075 ≤ q) :
    steepBound d ≤ q * steepBound (d+1) := by
  have hg : gain (d+1) ≤ gain d := by unfold gain; split_ifs <;> omega
  unfold steepBound shortBound
  rw [min_eq_right (by omega : d+4 ≤ 180), min_eq_right (by omega : d+1+4 ≤ 180)]
  refine quotient_step (localWeight_pos _) (localWeight_pos _) (by positivity)
    (by positivity) (weight_step hd hq he) ?_
  gcongr

private theorem grid_slope {d r j : ℕ} {q : ℝ}
    (hj : j ≤ r) (hr : r < d) (ht : d ≤ 176) (hd : 25 ≤ d - r)
    (hq : 1.03 ≤ q) (he : d - r < 81 → 1.075 ≤ q) :
    steepBound (d-j) ≤ q ^ j * steepBound d := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine (steep_step (d := d-(j+1)) (by omega) (by omega) hq
      (fun h => he (by omega))).trans ?_
    rw [show d-(j+1)+1 = d-j by omega, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith only [hq])

private theorem price_lt {d r q c : ℕ} (hr : r < d) (ht : d ≤ 176) (hd : 25 ≤ d - r)
    (hq : 1.03 ≤ (q : ℝ) / 1000) (he : d - r < 81 → 1.075 ≤ (q : ℝ) / 1000)
    (hc : gridCheck r q c) :
    gridPrice steepBound d r (c / 1000) < steepBound d := by
  refine lt_of_le_of_lt ?_ (mul_lt_of_lt_one_left (steep_pos d) hc.lt)
  rw [gridPrice, gridScale, sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [mul_assoc, mul_assoc]
  have hs := grid_slope (mem_range_succ_iff.mp hj) hr ht hd hq he
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left hs (by split <;> positivity)

def skipDiscount (v : ℕ) : ℝ :=
  if v < 40 then 0.999
  else if v < 133 then (if (v-40) % 3 = 0 then 0.902 else 0)
  else if v < 151 then (if (v-133) % 9 = 0 then 0.866 else 0)
  else if (v-151) % 17 = 0 then 0.756 else 0

private theorem depth_lower {u d : ℕ} (h : (2 : ℤ) ^ (u+1) ≤ 3 ^ d) :
    200 * (u+1) ≤ 317*d := by
  apply (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 2)).mp
  rw [Nat.mul_comm 200, pow_mul, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h 200).trans ?_
  rw [← pow_mul, Nat.mul_comm d, pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (by rw [show 317 = 200 + 117 by decide, pow_add]; norm_num) _

theorem skip_prices : GridPrices skipDiscount := by
  intro u hu d hpos ht hsize
  have hl := depth_lower hsize
  by_cases h₀ : u < 40
  · refine ⟨u, le_rfl, by norm_num [skipDiscount, h₀], by omega, ?_⟩
    rw [Nat.sub_self]
    simpa [gridPrice, skipDiscount, h₀] using
      mul_lt_of_lt_one_left (steep_pos d) (by norm_num : (0.999 : ℝ) < 1)
  by_cases h₁ : u < 133
  · let v := u - (u-40)%3
    have hv : skipDiscount v = (902 : ℕ) / (1000 : ℝ) := by
      unfold skipDiscount
      split_ifs <;> try norm_num
      all_goals omega
    refine ⟨v, by omega, by rw [hv]; norm_num, by omega, ?_⟩
    rw [hv]
    exact price_lt (q := 1075) (by omega) ht (by omega) (by norm_num) (by intro; norm_num)
      (grid_checks.1 (by omega))
  by_cases h₂ : u < 151
  · let v := u - (u-133)%9
    have hv : skipDiscount v = (866 : ℕ) / (1000 : ℝ) := by
      unfold skipDiscount
      split_ifs <;> try norm_num
      all_goals omega
    refine ⟨v, by omega, by rw [hv]; norm_num, by omega, ?_⟩
    rw [hv]
    exact price_lt (q := 1030) (by omega) ht (by omega) (by norm_num) (by intro; omega)
      (grid_checks.2.1 (by omega))
  let v := u - (u-151)%17
  have hv : skipDiscount v = (756 : ℕ) / (1000 : ℝ) := by
    unfold skipDiscount
    split_ifs <;> try norm_num
    all_goals omega
  refine ⟨v, by omega, by rw [hv]; norm_num, by omega, ?_⟩
  rw [hv]
  exact price_lt (q := 1030) (by omega) ht (by omega) (by norm_num) (by intro; omega)
    (grid_checks.2.2 (by omega))

end
end CollatzLocal.Narrow
end
