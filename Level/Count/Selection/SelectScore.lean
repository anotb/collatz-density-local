module

public import Level.Five.Filters

/-!
# The three clock penalties on the native cylinder

The index of each projection omits the first 41 trits. The coefficients
are rounded up in each debit. Up through level 2003, the operator is
multiplication by a constant. On later bands it is an L² contraction,
as a convex combination of the identity and three projection complements.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Five CollatzPosDens

variable {D : ℕ}

noncomputable def nativeScore (F : ResidueGroup D → ℝ) (x : ResidueGroup D) : ℝ :=
  F x - 0.19 * (0.217702461085 * proj 2003 F x + 0.196355326703 * proj 2115 F x +
    0.190096599398 * proj 2235 F x)

theorem select_avg_scale (a : ℝ) (f : ResidueGroup D → ℝ) :
    residueAvg D (fun y => a * f y) = a * residueAvg D f := by
  rw [residueAvg_def, residueAvg_def, ← mul_sum, mul_left_comm]

theorem nativeScore_sub (f g : ResidueGroup D → ℝ) :
    nativeScore (fun y => f y - g y) = fun y => nativeScore f y - nativeScore g y := by
  funext y
  simp only [nativeScore, proj_sub]
  ring

theorem nativeScore_sum (s : Finset ℕ) (f : ℕ → ResidueGroup D → ℝ) :
    nativeScore (fun y => ∑ i ∈ s, f i y) = fun y => ∑ i ∈ s, nativeScore (f i) y := by
  funext y
  simp only [nativeScore, proj_sum, ← mul_sum, sum_sub_distrib, sum_add_distrib]

theorem proj_nativeScore (k : ℕ) (f : ResidueGroup D → ℝ) :
    proj k (nativeScore f) = nativeScore (proj k f) := by
  unfold nativeScore
  simp only [proj_sub, proj_const_mul, proj_add, proj_proj,
    min_comm k 2003, min_comm k 2115, min_comm k 2235]

theorem detail_nativeScore (m n : ℕ) (f : ResidueGroup D → ℝ) :
    detail m n (nativeScore f) = nativeScore (detail m n f) := by
  unfold detail
  rw [nativeScore_sub, proj_nativeScore, proj_nativeScore]

theorem nativeScore_mean (f : ResidueGroup D → ℝ) :
    residueAvg D (nativeScore f) = 0.88521066643466 * residueAvg D f := by
  unfold nativeScore
  simp only [residueAvg_sub, select_avg_scale, residueAvg_add, residueAvg_proj]
  ring

theorem nativeScore_fixed {n : ℕ} (hn : n ≤ 2003) {f : ResidueGroup D → ℝ}
    (hf : proj n f = f) :
    nativeScore f = fun y => 0.88521066643466 * f y := by
  funext y
  rw [nativeScore, proj_of_fixed_of_le hn hf, proj_of_fixed_of_le (hn.trans (by decide)) hf,
    proj_of_fixed_of_le (hn.trans (by decide)) hf]
  ring

theorem nativeScore_cap {f : ResidueGroup D → ℝ}
    (h : ∀ x, proj 2003 f x ≤ 0.376 * 136) (x : ResidueGroup D) :
    proj 559 (nativeScore f) x ≤ 0.886 * 0.376 * 136 := by
  have hp := proj_mono 559 (g := fun _ => 0.376 * 136) h x
  rw [proj_const, proj_coarser (by decide : 559 ≤ 2003)] at hp
  rw [proj_nativeScore, nativeScore_fixed (by decide : 559 ≤ 2003) (proj_idem 559 f)]
  linarith only [hp]

private theorem abs_score (u v w z : ℝ) :
    |u - 0.19 * (0.217702461085 * v + 0.196355326703 * w + 0.190096599398 * z)| ≤
      |u| + 0.19 * (0.217702461085 * |v| + 0.196355326703 * |w| + 0.190096599398 * |z|) := by
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.19)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
  · norm_num [abs_mul]
  · norm_num [abs_mul]

theorem nativeScore_abs (f : ResidueGroup D → ℝ) :
    residueAvg D (fun x => |nativeScore f x|) ≤ 1.115 * residueAvg D (fun x => |f x|) := by
  have h := residueAvg_mono (fun x => abs_score (f x) (proj 2003 f x)
    (proj 2115 f x) (proj 2235 f x))
  change residueAvg D (fun x => |nativeScore f x|) ≤ _ at h
  refine h.trans ?_
  simp only [residueAvg_add, select_avg_scale]
  have hp : 0 ≤ residueAvg D (fun x => |f x|) := by
    simpa using residueAvg_mono (fun x => abs_nonneg (f x))
  linarith only [hp, residueAvg_abs_proj_le 2003 f, residueAvg_abs_proj_le 2115 f,
    residueAvg_abs_proj_le 2235 f]

private theorem score_square (u v w z : ℝ) :
    (u - 0.19 * (0.217702461085 * v + 0.196355326703 * w + 0.190096599398 * z)) ^ 2 ≤
    0.88521066643466 * u ^ 2 + 0.04136346760615 * (u - v) ^ 2 +
      0.03730751207357 * (u - w) ^ 2 + 0.03611835388562 * (u - z) ^ 2 := by
  let t := u - 0.19 * (0.217702461085 * v + 0.196355326703 * w + 0.190096599398 * z)
  have he : t ^ 2 = t * (0.88521066643466 * u + 0.04136346760615 * (u - v) +
      0.03730751207357 * (u - w) + 0.03611835388562 * (u - z)) := by
    rw [sq]
    congr 1
    unfold t
    ring
  change t ^ 2 ≤ _
  linarith only [he, sq_nonneg (t - u), sq_nonneg (t - (u-v)),
    sq_nonneg (t - (u-w)), sq_nonneg (t - (u-z))]

private theorem high_square (k : ℕ) (f : ResidueGroup D → ℝ) :
    residueAvg D (fun x => (f x - proj k f x) ^ 2) ≤ residueAvg D (fun x => f x ^ 2) := by
  have h := residueAvg_sq_detail_le (le_max_left k D) f
  simpa only [detail, proj_eq_of_le (le_max_right k D)] using h

theorem nativeScore_square (f : ResidueGroup D → ℝ) :
    residueAvg D (fun x => nativeScore f x ^ 2) ≤ residueAvg D (fun x => f x ^ 2) := by
  have h := residueAvg_mono (fun x => score_square (f x) (proj 2003 f x)
    (proj 2115 f x) (proj 2235 f x))
  refine h.trans ?_
  simp only [residueAvg_add, select_avg_scale]
  linarith only [high_square 2003 f, high_square 2115 f, high_square 2235 f]

/-- Multiplier for a band ending at n in the free trits. -/
noncomputable def bandScale (n : ℕ) : ℝ := if n ≤ 2003 then 0.886 else 1

theorem score_band_bound {m n : ℕ} (hmn : m ≤ n) (f : ResidueGroup D → ℝ) :
    residueAvg D (fun x => detail m n (nativeScore f) x ^ 2) ≤
      bandScale n ^ 2 * residueAvg D (fun x => detail m n f x ^ 2) := by
  rw [detail_nativeScore, bandScale]
  split
  · rename_i hn
    rw [nativeScore_fixed hn (proj_detail_eq hmn le_rfl f)]
    simp only [mul_pow, select_avg_scale]
    exact mul_le_mul_of_nonneg_right (by norm_num)
      (by simpa using residueAvg_mono fun x => sq_nonneg (detail m n f x))
  · rw [one_pow, one_mul]
    exact nativeScore_square _

end CollatzLocal.Narrow
end
