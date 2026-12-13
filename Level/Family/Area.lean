module

public import Level.Family.Layer

/-!
# Total available mass and the cost of the last sixteen bits

The full mass below X is bounded by a telescoping fourth-root sum.
In the upper band every weight is at most 2^29 times X^(-3/4).
-/

@[expose] public section
namespace FourRoute.Ten.Tree
open Finset

private theorem mono {x y : ℕ} (h : x ≤ y) : root x ≤ root y :=
  Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (Nat.cast_le.mpr h))

private theorem tangent {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    b ^ 4 - a ^ 4 ≤ 4 * (b - a) * b ^ 3 := by
  have hp := ha.trans hb
  have h : 0 ≤ (b - a) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by positivity
  linarith only [h]

private theorem one_weight (u : ℕ) :
    wt (u+1) ≤ 524288 * (root (u+1) - root u) := by
  have h := tangent (root_nonneg u) (mono (Nat.le_succ u))
  rw [root_pow, root_pow, Nat.cast_succ] at h
  have hv : (val (u+1) : ℝ) < 131072 := by exact_mod_cast val_lt (u+1)
  rw [wt, div_le_iff₀ (pow_pos (root_pos (Nat.succ_pos u)) _)]
  linarith only [h,hv]

private theorem total (X : ℕ) : ∑ u ∈ range (X+1), wt u ≤ 524288 * root X := by
  induction X with
  | zero => simp [wt, root]
  | succ X ih =>
    rw [sum_range_succ]
    linarith only [ih, one_weight X]

theorem light_mass (X j : ℕ) : ∑ u ∈ layer X j, wt u ≤ 524288 * root X := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => wt_nonneg u)) (total X)
  exact fun _ hu => mem_range.mpr (Nat.lt_succ_of_lt (mem_layer.mp hu).1)

theorem heavy_one {X u : ℕ} (hu : 0 < u) (h : X ≤ 2 ^ 16 * u) :
    wt u * root X ^ 3 ≤ 2 ^ 29 := by
  have hh : root X ≤ 16 * root u := by
    have hp := root_pos hu
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
    rw [mul_pow, root_pow, root_pow]
    norm_num
    exact_mod_cast h
  have hc := pow_le_pow_left₀ (root_nonneg _) hh 3
  rw [mul_pow] at hc
  have hv : (val u : ℝ) ≤ 131072 := by exact_mod_cast (val_lt u).le
  have hm := mul_le_mul hv hc (pow_nonneg (root_nonneg _) _) (by norm_num)
  rw [wt, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (root_pos hu) _)]
  linarith only [hm]

theorem heavy_sum {X j : ℕ} (hx : 0 < X)
    (h : 2 ^ 30 * ((layer X j).card : ℝ) ≤ root X ^ 3) :
    ∑ u ∈ (layer X j).filter (fun u => ¬2 ^ 16 * u < X), wt u ≤ 1/2 := by
  apply le_of_mul_le_mul_right _ (pow_pos (root_pos hx) 3)
  rw [sum_mul]
  let A := (layer X j).filter fun u => ¬2 ^ 16 * u < X
  calc
    _ ≤ ∑ _u ∈ A, (2 : ℝ) ^ 29 := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨hv, hw⟩ := mem_filter.mp hu
      exact heavy_one (mem_layer.mp hv).2.1.pos (le_of_not_gt hw)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have hc : (A.card : ℝ) ≤ (layer X j).card := by
        exact Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      linarith only [hc,h]

end FourRoute.Ten.Tree
end
