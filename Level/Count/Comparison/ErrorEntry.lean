module

public import Level.Count.Comparison.ErrorExcess

/-!
# Integer certificate for the two entrance windows

Use exact binomial rows with successive coefficients obtained by the
Pascal ratio. There are four positive-part sums, one for each boundary.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Endpoint
open Finset

def rowAux (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | r + 1, i, c => c * f i + rowAux n f r (i + 1) (c * (n - i) / (i + 1))

def row (n : ℕ) (f : ℕ → ℕ) : ℕ := rowAux n f (n + 1) 0 1

theorem row_eq (n : ℕ) (f : ℕ → ℕ) :
    row n f = ∑ i ∈ range (n + 1), n.choose i * f i := by
  have aux (r i : ℕ) :
      (∑ j ∈ range i, n.choose j * f j) + rowAux n f r i (n.choose i) =
        ∑ j ∈ range (i + r), n.choose j * f j := by
    induction r generalizing i with
    | zero => simp [rowAux]
    | succ r ih =>
      rw [rowAux, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos i),
        ← add_assoc, ← sum_range_succ, show i + r.succ = i + 1 + r by omega]
      exact ih (i+1)
  simpa [row] using aux (n+1) 0

theorem row_cast (n : ℕ) (f : ℕ → ℕ) :
    (row n f : ℝ) = ∑ i ∈ range (n+1), (n.choose i : ℝ) * f i := by
  simp only [row_eq, Nat.cast_sum, Nat.cast_mul]

variable {h n x : ℕ}

theorem row_le (f : ℕ → ℕ) (hc : 2 * row n f * 1000000000000 ≤ x * 2 ^ n) :
    2 / (2 : ℝ) ^ n * (row n f : ℝ) ≤ x / (1000000000000 : ℝ) := by
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hc

theorem shortfall_le (hc : 2 * row n (fun i => h-i) * 1000000000000 ≤ x * 2 ^ n) :
    shortfall h n ≤ x / (1000000000000 : ℝ) := by
  rw [shortfall_formula, ← row_cast n (fun i => h-i)]
  exact row_le _ hc

theorem surplus_le (hc : 2 * row n (fun i => i-h) * 1000000000000 ≤ x * 2 ^ n) :
    surplus h n ≤ x / (1000000000000 : ℝ) := by
  rw [surplus_formula, ← row_cast n (fun i => i-h)]
  exact row_le _ hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem two_windows :
    0.376 * (shortfall 112 246 + surplus 112 207 + (shortfall 232 509 + surplus 232 429)) ≤
      0.745 := by
  have h₁ := shortfall_le (h := 112) (n := 246) (x := 567804431536) (by decide +kernel)
  have h₂ := surplus_le (h := 112) (n := 207) (x := 833084907204) (by decide +kernel)
  have h₃ := shortfall_le (h := 232) (n := 509) (x := 192946461198) (by decide +kernel)
  have h₄ := surplus_le (h := 232) (n := 429) (x := 386028930451) (by decide +kernel)
  norm_num at h₁ h₂ h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

end CollatzLocal.Narrow.Endpoint
end
