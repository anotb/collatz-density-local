module

public import Level.Five.Filters

/-!
# Adjacent trit bands with a decreasing sequence of forecasts

The sum of the replacement errors is controlled by the total loss
between the first forecast and the last. It is independent of the
number of trit bands in the partition.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset Five CollatzPosDens

variable {D : ℕ} {K : ℕ → ℕ}

noncomputable def selectBands (K : ℕ → ℕ) (H : ℕ → ResidueGroup D → ℝ) (n : ℕ)
    (x : ResidueGroup D) : ℝ :=
  ∑ i ∈ range n, detail (K i) (K (i+1)) (H i) x

noncomputable def selectTail (K : ℕ → ℕ) (H : ℕ → ResidueGroup D → ℝ) (n : ℕ)
    (x : ResidueGroup D) : ℝ :=
  ∑ i ∈ range n, detail (K 0) (K (i+1)) (fun y => H (i+1) y - H i y) x

theorem select_telescope (K : ℕ → ℕ) (H : ℕ → ResidueGroup D → ℝ) (n : ℕ)
    (x : ResidueGroup D) :
    detail (K 0) (K n) (H n) x = selectBands K H n x + selectTail K H n x := by
  let a (i : ℕ) := detail (K 0) (K i) (H i) x
  have h : a 0 = 0 := by simp [a]
  calc
    _ = ∑ i ∈ range n, (a (i+1) - a i) := by rw [sum_range_sub, h, sub_zero]
    _ = _ := by
      rw [selectBands, selectTail, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [a, detail_sub, detail, proj_sub]
      ring

theorem select_tail_abs (K : ℕ → ℕ) (H : ℕ → ResidueGroup D → ℝ) (n : ℕ)
    (hl : ∀ i < n, ∀ x, H (i+1) x ≤ H i x) :
    residueAvg D (fun x => |selectTail K H n x|) ≤
      2 * (residueAvg D (H 0) - residueAvg D (H n)) := by
  let B (i : ℕ) := detail (K 0) (K (i+1)) (fun y => H (i+1) y - H i y)
  calc
    _ ≤ residueAvg D (fun x => ∑ i ∈ range n, |B i x|) :=
      residueAvg_mono fun _ => abs_sum_le_sum_abs ..
    _ = ∑ i ∈ range n, residueAvg D (fun x => |B i x|) :=
      residueAvg_sum (range n) fun i x => |B i x|
    _ ≤ ∑ i ∈ range n, 2 * (residueAvg D (H i) - residueAvg D (H (i+1))) := by
      refine sum_le_sum fun i hi => ?_
      refine (residueAvg_abs_detail_le (K 0) (K (i+1))
        (fun y => H (i+1) y - H i y)).trans_eq ?_
      have he (x : ResidueGroup D) : |H (i+1) x - H i x| = H i x - H (i+1) x :=
        abs_of_nonpos (sub_nonpos.mpr (hl i (mem_range.mp hi) x)) |>.trans (neg_sub _ _)
      simp only [he, residueAvg_sub]
    _ = _ := by rw [← mul_sum, sum_range_sub' (fun i => residueAvg D (H i))]

private theorem bands_fixed (hk : Monotone K) (H : ℕ → ResidueGroup D → ℝ) (n : ℕ) :
    proj (K n) (selectBands K H n) = selectBands K H n := by
  unfold selectBands
  rw [proj_sum (K n) (range n) (fun i => detail (K i) (K (i+1)) (H i))]
  funext x
  refine sum_congr rfl fun i hi => ?_
  exact congrFun (proj_detail_eq (hk (Nat.le_succ i)) (hk (mem_range.mp hi)) _) x

private theorem energy_plus {f g : ResidueGroup D → ℝ}
    (ho : residueAvg D (fun x => f x * g x) = 0) :
    residueAvg D (fun x => (f x + g x) ^ 2) =
      residueAvg D (fun x => f x ^ 2) + residueAvg D (fun x => g x ^ 2) := by
  have he (x : ResidueGroup D) :
      (f x + g x) ^ 2 = f x ^ 2 + g x ^ 2 + (f x * g x + f x * g x) := by ring
  simp only [he, residueAvg_add, ho, add_zero]

theorem select_bands_energy (hk : Monotone K) (H : ℕ → ResidueGroup D → ℝ) (n : ℕ) :
    residueAvg D (fun x => selectBands K H n x ^ 2) =
      ∑ i ∈ range n, residueAvg D (fun x => detail (K i) (K (i+1)) (H i) x ^ 2) := by
  induction n with
  | zero => simp [selectBands]
  | succ n ih =>
    have he (x : ResidueGroup D) : selectBands K H (n+1) x =
        selectBands K H n x + detail (K n) (K (n+1)) (H n) x := by
      rw [selectBands, selectBands, sum_range_succ]
    have ho := orthogonal_of_proj (bands_fixed hk H n)
      (proj_detail_zero le_rfl (hk (Nat.le_succ n)) (H n))
    simp only [he, energy_plus ho, ih, sum_range_succ]

end CollatzLocal.Narrow
end
