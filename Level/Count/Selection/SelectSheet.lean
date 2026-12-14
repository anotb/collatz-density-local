module

public import Level.Count.Selection.SelectScore

/-!
# The 45 individual norm budgets for the 600-trit entrance

Endpoints count only the trits above the native address. Each budget
is for the unpenalised detail and is an integer in units of 10⁻¹².
The checked total uses a multiplier of 886 or 1000 in units of 10⁻³.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens Five

def cut600 (i : ℕ) : ℕ :=
  ([559, 569, 581, 593, 605, 621, 637, 653, 669, 687, 705, 723, 741,
    759, 779, 799, 817, 835, 853, 875, 899, 923, 947, 974, 1004, 1034,
    1064, 1094, 1124, 1164, 1204, 1254, 1314, 1384, 1464, 1564, 1664, 1759, 1839,
    1919, 1957, 2003, 2019, 2079, 2139, 2359] : List ℕ)[min i 45]?.getD 2359

/-- Each allowance includes one percent above the countwise estimate. -/
def rawBudget600 (i : ℕ) : ℕ :=
  ([9267368076, 9634914821, 9115311256, 8607026871, 9402119969, 8579601938,
    7857313301, 7348138257, 7126100969, 6584348389, 5992063631, 5551252084,
    5068170765, 4925905362, 4519548524, 3916885053, 3649455514, 3358468957,
    3408659323, 3249795630, 2952513857, 2696110553, 2626345781, 2541803650,
    2294320130, 2117132113, 1960431114, 1854832765, 1963457620, 1847631086,
    1919704600, 1970733143, 2007906748, 2048338475, 2216123292, 2250876936,
    2447249830, 2744874813, 4207774953, 10073675233, 25634709597, 12757182999,
    7736714931, 9394684282, 2540663061] : List ℕ)[i]?.getD 0

noncomputable def budget600 (i : ℕ) : ℝ := (rawBudget600 i : ℝ) / 1000000000000

private def charge600 (i : ℕ) : ℕ :=
  (if cut600 (i + 1) ≤ 2003 then 886 else 1000) * rawBudget600 i

private def sumCharge600 : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumCharge600 n + charge600 n ^ 2

theorem cut600_order : Monotone cut600 := by
  have h : ∀ i < 45, cut600 i ≤ cut600 (i + 1) := by decide +kernel
  apply monotone_nat_of_le_succ
  intro i
  rcases lt_or_ge i 45 with hi | hi
  · exact h i hi
  unfold cut600
  rw [min_eq_right hi, min_eq_right (hi.trans (Nat.le_succ i))]

theorem cut600_first : cut600 0 = 559 := by decide
theorem cut600_last : cut600 45 = 2359 := by decide

private theorem charge600_cast (i : ℕ) :
    (bandScale (cut600 (i + 1)) ^ 2 * budget600 i ^ 2) * 1000000000000000 ^ 2 =
      (↑(charge600 i ^ 2) : ℝ) := by
  unfold charge600 bandScale budget600
  split <;> push_cast <;> ring

private theorem sumCharge600_cast (n : ℕ) :
    (∑ i ∈ range n, bandScale (cut600 (i + 1)) ^ 2 * budget600 i ^ 2) *
      1000000000000000 ^ 2 = (sumCharge600 n : ℝ) := by
  induction n with
  | zero => simp [sumCharge600]
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih, charge600_cast, sumCharge600, Nat.cast_add]

theorem budget600_total :
    (∑ i ∈ range 45, bandScale (cut600 (i + 1)) ^ 2 * budget600 i ^ 2) ≤
      0.041750169 ^ 2 := by
  have h : sumCharge600 45 ≤ 41750169000000 ^ 2 := by decide +kernel
  apply le_of_mul_le_mul_right _ (by norm_num : (0 : ℝ) < 1000000000000000 ^ 2)
  rw [sumCharge600_cast]
  have he : (0.041750169 : ℝ) ^ 2 * 1000000000000000 ^ 2 =
      (↑(41750169000000 ^ 2 : ℕ) : ℝ) := by norm_num
  rw [he]
  exact Nat.cast_le.mpr h

set_option exponentiation.threshold 1050 in
theorem native_offset_bound :
    0.751 * 86 * 20 * √((3 : ℝ) ^ 519 / 2 ^ 949) ≤ 0.0000000004 := by
  have h : √((3 : ℝ) ^ 519 / 2 ^ 949) ≤ 1 / 10000000000000 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num⟩
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 0.751 * 86 * 20)).trans
    (by norm_num)

end CollatzLocal.Narrow
end
