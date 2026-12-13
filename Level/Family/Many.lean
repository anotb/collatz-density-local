module

public import Level.Family.Area

/-!
# A large layer before the depth cap

Either a layer already has enough vertices, or almost all its mass
fits under the bound for taking another inverse step. Growth in the
latter case would exceed the sum over every integer below X.
-/

@[expose] public section
namespace FourRoute.Ten.Tree
open Finset

private theorem first_mass {X : ℕ} (hx : 5 < X) :
    1100 ≤ ∑ u ∈ layer X 0, wt u := by
  have hp := root_pos (by decide : 0 < 5)
  have hc : root 5 ^ 3 ≤ 5 := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by norm_num)
    rw [root_cube]
    norm_num
  refine le_trans ?_ (single_le_sum (f := wt) (fun u _ => wt_nonneg u) (tip hx))
  rw [wt, val_tip, le_div_iff₀ (by positivity)]
  push_cast
  linarith only [hc]

private theorem increase {a b c d x : ℝ} (hi : 100 + 1000 * x ≤ a)
    (hh : c ≤ 1 / 2) (hs : b + c = a) (hl : 1.01 * b ≤ d) :
    100 + 1000 * (x * 1.01) ≤ d := by
  linarith only [hi, hh, hs, hl]

theorem build_up {X J : ℕ} (hx : 5 < X)
    (h : ∀ i < J, 2 ^ 30 * ((layer X i).card : ℝ) ≤ root X ^ 3) :
    100 + 1000 * 1.01 ^ J ≤ ∑ u ∈ layer X J, wt u := by
  induction J with
  | zero =>
    norm_num
    exact first_mass hx
  | succ j ih =>
    have hi := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hh := heavy_sum (show 0 < X by omega) (h j (Nat.lt_succ_self j))
    let p (u : ℕ) := 2 ^ 16 * u < X
    have hsum := sum_filter_add_sum_filter_not (layer X j) p wt
    have hl := lift_mass (filter_subset p (layer X j)) (fun _ hu => (mem_filter.mp hu).2)
    unfold p at hl hsum
    rw [pow_succ]
    exact increase hi hh hsum hl

private theorem outgrows {n : ℕ} (hn : 40 ≤ n) :
    524288 * root (3 ^ n) ≤ 1000 * 1.01 ^ (64 * n) := by
  have h : (2 : ℝ) * 3 ≤ (1.01 ^ (64 : ℕ)) ^ 4 := by
    refine le_trans (b := ((5:ℝ) / 3) ^ 4) (by norm_num) ?_
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hs : (524288 : ℝ) ^ 4 ≤ 1000 ^ 4 * 2 ^ n := by
    have h2 : (2 : ℝ) ^ 40 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith only [h2]
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [mul_pow, root_pow, Nat.cast_pow, Nat.cast_ofNat, mul_pow, pow_mul,
    ← pow_mul (1.01 ^ (64 : ℕ)), Nat.mul_comm n 4, pow_mul]
  calc
    _ ≤ 1000 ^ 4 * 2 ^ n * 3 ^ n := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 1000 ^ 4 * (2 * 3) ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h _) (by norm_num)

/-- One fixed-depth family suffices. Its members need not traverse
the upper band for the first time at that depth. -/
theorem many {n : ℕ} (hn : 40 ≤ n) :
    ∃ j < 64 * n, root (3 ^ n) ^ 3 < 2 ^ 30 * ((layer (3 ^ n) j).card : ℝ) := by
  by_contra! h
  have hx : 5 < 3 ^ n := lt_of_lt_of_le (by decide : 5 < 3 ^ 2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hlow := (build_up hx h).trans (light_mass _ _)
  linarith only [hlow, outgrows hn]

end FourRoute.Ten.Tree
end
