module

public import D37Restart
public import Level.Five.GateNarrowActiveClock
public import Level.Five.GateNarrowErrorTotal

/-! Transport and booking at each active date from 25 on.
    The first histogram can lie over any translate of the strip. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Restart

open Finset CollatzPosDens.Level.FixedTime Five
open CollatzPosDens hiding scale
open Active hiding Seed family Weighted Decreasing Inherited B hist M drops booked total mark clock family_prefix
    family_shape family_head family_sum family_sum_add extendWeight_eq extendWeight_weighted
    extendWeight_inherited inherited_decreasing mem_family weight_tails family_offset one_weighted
    one_inherited B_nonneg M_nonneg drops_nonneg drops_zero booked_nonneg M_le_total total_of_inherited
    descendants_le delay delay_total through_date M_next total_diff hist_nonneg hist_pair hist_pair_sum
    B_hist row_spaced hist_cap M_hist M_next_hist mark_hist booked_zero reset_upper reset_central
    late_input clock_proj mark_as_branches mark_next_le mark_complement clock_next_le mark_window
    clock_scaled

section Delay

variable {A : Finset BWord} {α : BWord → ℝ} {i j n q : ℕ}

theorem B_nonneg (hα : Weighted A α) (t : ℕ) (hj : j ≤ 256) : 0 ≤ B A α t j :=
  sum_nonneg fun _ hu =>
    mul_nonneg (mul_nonneg scale_pos.le (hα _ hj _ hu).1) (rawTerm_nonneg _ _)

theorem M_nonneg (hα : Weighted A α) (t : ℕ) (hj : j ≤ 256) : 0 ≤ M A α t j :=
  sum_nonneg fun _ hu =>
    mul_nonneg (mul_nonneg scale_pos.le (hα _ hj _ hu).1) (value_nonneg _ _ _ _ _)

theorem drops_nonneg (hα : Decreasing A α) (t : ℕ) (hj : j < 256) :
    0 ≤ drops A α t j :=
  sum_nonneg fun u hu => sum_nonneg fun v hv =>
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (hα j hj u hu v hv)) scale_pos.le)
      (value_nonneg _ _ _ _ _)

theorem drops_zero (hα : Inherited A α) (t : ℕ) (hj : j < 256) :
    drops A α t j = 0 := by
  refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
  rw [hα j hj u hu v hv, sub_self, zero_mul, zero_mul]

theorem booked_nonneg (hα : Decreasing A α) (t : ℕ) (hj : j ≤ 256) :
    0 ≤ booked A α t j :=
  sum_nonneg fun _ hk => drops_nonneg hα t ((mem_range.mp hk).trans_le hj)

theorem M_le_total (hα : Decreasing A α) (t : ℕ) (hj : j ≤ 256) :
    M A α t j ≤ total A α t j := le_add_of_nonneg_right (booked_nonneg hα t hj)

theorem total_of_inherited (hα : Inherited A α) (t : ℕ) (hj : j ≤ 256) :
    total A α t j = M A α t j := by
  rw [total, booked, sum_eq_zero (fun _ hk => drops_zero hα t ((mem_range.mp hk).trans_le hj)),
    add_zero]

theorem descendants_le (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hs : 25 ≤ j) (hi : i ≤ n) (hj : j + n ≤ 256) (hq : d (j + n) - d j ≤ q) :
    (∑ w ∈ family A (j + n), scale * α w * continuation t (q - (d (j + n) - d j)) w) ≤
      ∑ u ∈ family A j, scale * α u * value t j i q u := by
  have h₀ : j + n ≤ 259 := by omega
  rw [family_sum_add hA hs hj]
  refine sum_le_sum fun u hu => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (value_anti hi h₀ hq t u)
    (mul_nonneg scale_pos.le (hα j (by omega) u hu).1))
  rw [value_expand h₀ hq, mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [tails_count h₀ hv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (weight_tails hm hj hu hv).2 scale_pos.le)
    (continuation_nonneg _ _ _)

theorem delay (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hs : 25 ≤ j) (hj : j < 254) : B A α t (j + 3) ≤ M A α t j := by
  have h := descendants_le hA hα hm t hs (j := j) (n := 3) ((look_le j).trans (by decide))
    (by omega) (q := curQ j) le_rfl
  simpa only [B, M, curQ, Nat.sub_self, continuation_zero] using h

theorem delay_total (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hs : 25 ≤ j) (hj : j < 254) : B A α t (j + 3) ≤ total A α t j :=
  (delay hA hα hm t hs hj).trans (M_le_total hm t (by omega))

theorem through_date (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hs : 25 ≤ j) (hj : j + n ≤ 256) (hn : n ≤ 3) (hl : look j ≤ n) :
    (∑ u ∈ family A (j + n), scale * α u * continuation t (d (j + 3) - d (j + n)) u) ≤
      M A α t j := by
  have h₀ := d_le (Nat.le_add_right j n) (by omega)
  have h₁ := d_le (i := j + n) (j := j + 3) (by omega) (by omega)
  have he : curQ j - (d (j + n) - d j) = d (j + 3) - d (j + n) := by unfold curQ; omega
  rw [← he]
  exact descendants_le hA hα hm t hs hl hj (by unfold curQ; omega)

theorem M_next (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hs : 25 ≤ j) (hj : j < 256) :
    M A α t (j + 1) + drops A α t j =
      ∑ u ∈ family A j, scale * α u * value t j (1 + look (j + 1)) (nextQ j) u := by
  have hl := look_le (j + 1)
  have hq : d (j+(look (j + 1) + 1)) - d j ≤ nextQ j :=
    Nat.sub_le_sub_right (d_le (j := j + 4) (by omega) (by omega)) _
  rw [M, drops, family_sum hA hs hj.le, ← sum_add_distrib, Nat.add_comm 1 (look (j + 1))]
  refine sum_congr rfl fun u _ => ?_
  rw [value_front (by omega) hq, next_add hj, Nat.add_sub_cancel,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  ring

theorem total_diff (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) :
    total A α t (j + 1) - total A α t j = M A α t (j + 1) + drops A α t j - M A α t j := by
  rw [total, total, booked, booked, sum_range_succ]
  ring

end Delay

/-!
## Parent histograms with one common normalization

The entering strip grows by at most 2⁻¹⁰⁰ at each retained block.
At a prescribed time the odd-source spacing estimate applies at
every precision through the new forecast horizon.
-/

section Hist

variable {A : Finset BWord} {α : BWord → ℝ} {t j q S : ℕ} {u : BWord}

theorem hist_nonneg (hα : Weighted A α) (hj : j ≤ 256) (t q S : ℕ) (x : ResidueGroup q) :
    0 ≤ hist A α t j q S x := by
  unfold hist
  refine mul_nonneg (by positivity) (sum_nonneg fun w hw => ?_)
  exact mul_nonneg (mul_nonneg scale_pos.le (hα _ hj _ (mem_filter.mp hw).1).1)
    (rawTerm_nonneg _ _)

theorem hist_pair (A : Finset BWord) (α : BWord → ℝ) (t j q S : ℕ)
    (f : ResidueGroup q → ℝ) :
    residueAvg q (fun x => hist A α t j q S x * f x) =
      ∑ u ∈ family A j with u.length = S,
        scale * α u * rawTerm t u * f ((bsrc u t).num : ResidueGroup q) := by
  let z := fun u : BWord => ((bsrc u t).num : ResidueGroup q)
  let W := (family A j).filter fun u => u.length = S
  have hc (x : ResidueGroup q) : hist A α t j q S x * f x =
      3 ^ q * ∑ u ∈ W with z u = x, scale * α u * rawTerm t u * f (z u) := by
    rw [hist, mul_assoc, sum_mul, show W.filter (fun u => z u = x) =
      (family A j).filter (fun u => u.length = S ∧ z u = x) from filter_filter _ _ _]
    refine congrArg ((3 : ℝ) ^ q * ·) (sum_congr rfl fun u hu => ?_)
    rw [(mem_filter.mp hu).2.2]
  rw [residueAvg_def]
  simp only [hc]
  rw [← mul_sum, inv_mul_cancel_left₀ (by positivity)]
  exact sum_fiberwise W z (fun u => scale * α u * rawTerm t u * f (z u))

theorem hist_pair_sum_span (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256)
    (q : ℕ) (f : ℕ → ResidueGroup q → ℝ) :
    (∑ S ∈ span j, residueAvg q (fun x => hist A α t j q S x * f S x)) =
      ∑ u ∈ family A j, scale * α u * rawTerm t u *
        f u.length ((bsrc u t).num : ResidueGroup q) := by
  rw [← sum_fiberwise_of_maps_to (s := family A j) (t := span j) (g := List.length)
    (fun _ h => (family_shape hA hj h).2.2)]
  refine sum_congr rfl fun S _ => ?_
  rw [hist_pair]
  exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]

theorem hist_pair_sum (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256)
    (q : ℕ) (f : ℕ → ResidueGroup q → ℝ) (h25 : j ≠ 25 := by omega) :
    (∑ S ∈ window j, residueAvg q (fun x => hist A α t j q S x * f S x)) =
      ∑ u ∈ family A j, scale * α u * rawTerm t u *
        f u.length ((bsrc u t).num : ResidueGroup q) := by
  rw [← span_old h25]
  exact hist_pair_sum_span hA α t hj q f

theorem B_hist_span (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256) (q : ℕ) :
    B A α t j = ∑ S ∈ span j, residueAvg q (hist A α t j q S) := by
  simpa only [B, mul_one] using (hist_pair_sum_span hA α t hj q (fun _ _ => 1)).symm

theorem B_hist (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256) (q : ℕ) (h25 : j ≠ 25 := by omega) :
    B A α t j = ∑ S ∈ window j, residueAvg q (hist A α t j q S) := by
  rw [← span_old h25]
  exact B_hist_span hA α t hj q

theorem row_spaced_span (hA : Seed A) (ht : 1 ≤ t) (hj : j < 256) (hq : q ≤ nextQ j)
    (hs : S ∈ span j) :
    Spaced q (0.376 / scale) t ((family A j).filter fun u => u.length = S) := by
  obtain ⟨ξ, hξ⟩ := hA
  refine odd_strip_spaced (b := ξ) (a := 1 / 2 ^ 67 + 1 / 2 ^ 78)
    (D := d j) (S := S) ht (by positivity) ?_ ?_
  · intro w hw
    obtain ⟨hw, hl⟩ := mem_filter.mp hw
    obtain ⟨ho, he, _⟩ := family_shape ⟨ξ,hξ⟩ hj.le hw
    obtain ⟨ha, hb⟩ := family_offset hξ hj.le hw
    exact ⟨hl, ho, he, ha, by rwa [← add_assoc]⟩
  · unfold scale
    linarith only [packing_span hj hq hs]

theorem row_spaced (hA : Seed A) (ht : 1 ≤ t) (hj : j < 256) (hq : q ≤ nextQ j)
    (hs : S ∈ window j) :
    Spaced q (0.376 / scale) t ((family A j).filter fun u => u.length = S) :=
  row_spaced_span hA ht hj hq (window_sub hs)

theorem hist_cap (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t)
    (hj : j < 256) (hq : q ≤ nextQ j) (S : ℕ) (x : ResidueGroup q) :
    hist A α t j q S x ≤ 0.376 := by
  by_cases hs : S ∈ span j
  · let f : ResidueGroup q → ℝ := fun y => if y = x then 1 else 0
    have hf (y : ResidueGroup q) : 0 ≤ f y := by unfold f; split <;> norm_num
    have hsp := row_spaced_span hA ht hj hq hs f
    simp only [abs_of_nonneg (hf _)] at hsp
    have hmean : residueAvg q f = ((3 : ℝ) ^ q)⁻¹ := by simp [residueAvg_def, f]
    have he : residueAvg q (fun y => hist A α t j q S y * f y) =
        ((3 : ℝ) ^ q)⁻¹ * hist A α t j q S x := by
      simp [residueAvg_def, f, mul_ite]
    rw [hmean] at hsp
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ((3 : ℝ) ^ q)⁻¹)
    rw [← he, hist_pair]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left hsp scale_pos.le).trans_eq ?_)
    · rw [weigh, mul_sum]
      refine sum_le_sum fun w hw => ?_
      have hm := (hα j hj.le w (mem_filter.mp hw).1).2
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (mul_nonneg (rawTerm_nonneg _ _) (hf _)) hm) scale_pos.le
    · field_simp [scale_pos.ne']
  · rw [hist, sum_eq_zero, mul_zero]
    · norm_num
    intro w hw
    obtain ⟨hm, hl, _⟩ := mem_filter.mp hw
    exact (hs (hl ▸ (family_shape hA hj.le hm).2.2)).elim

end Hist

section Pair
variable {A : Finset BWord} {j : ℕ}

theorem M_hist_span (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j < 256) :
    M A α t j = ∑ S ∈ span j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * proj (curQ j) (law j (look j) (nextQ j) S) x) := by
  rw [hist_pair_sum_span hA α t hj.le (nextQ j)
    (fun S => proj (curQ j) (law j (look j) (nextQ j) S))]
  refine sum_congr rfl fun u _ => ?_
  have hl := look_le j
  rw [law_proj (cur_le_next hj) (by omega) (q_look hj.le), residueReduction_intCast, value,
    ← mul_assoc (scale * α u)]

theorem M_hist (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j < 256) (h25 : j ≠ 25 := by omega) :
    M A α t j = ∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * proj (curQ j) (law j (look j) (nextQ j) S) x) := by
  rw [← span_old h25]
  exact M_hist_span hA α t hj

theorem M_next_hist_span (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hs : 25 ≤ j) (hj : j < 256) :
    M A α t (j + 1) + drops A α t j = ∑ S ∈ span j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * law j (1 + look (j + 1)) (nextQ j) S x) := by
  rw [M_next hA α t hs hj, hist_pair_sum_span hA α t hj.le (nextQ j)
    (law j (1 + look (j + 1)) (nextQ j))]
  exact sum_congr rfl fun u _ => by rw [value, ← mul_assoc (scale * α u)]

theorem M_next_hist (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hs : 25 ≤ j) (hj : j < 256) (h25 : j ≠ 25 := by omega) :
    M A α t (j + 1) + drops A α t j = ∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * law j (1 + look (j + 1)) (nextQ j) S x) := by
  rw [← span_old h25]
  exact M_next_hist_span hA α t hs hj

theorem mark_hist_span (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256) (F : ℕ → ℝ) :
    mark A α t j F = ∑ S ∈ span j, residueAvg (curQ j)
      (fun x => hist A α t j (curQ j) S x * suffixLaw (curQ j) S F x) :=
  (hist_pair_sum_span hA α t hj (curQ j) (fun S => suffixLaw (curQ j) S F)).symm

theorem mark_hist (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256) (F : ℕ → ℝ) (h25 : j ≠ 25 := by omega) :
    mark A α t j F = ∑ S ∈ window j, residueAvg (curQ j)
      (fun x => hist A α t j (curQ j) S x * suffixLaw (curQ j) S F x) := by
  rw [← span_old h25]
  exact mark_hist_span hA α t hj F

end Pair

section Mark
variable {A : Finset BWord} {α : BWord → ℝ} {j q : ℕ} {F G : ℕ → ℝ}

theorem clock_proj_span (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256)
    (hq : curQ j ≤ q) (hF : ForecastTest F) :
    clock A α t j (waitAvg (q - curQ j) F) =
      booked A α t j + ∑ S ∈ span j, residueAvg q (fun x =>
        hist A α t j q S x * proj (curQ j) (suffixLaw q S F) x) := by
  rw [clock, add_comm, hist_pair_sum_span hA α t hj q (fun S => proj (curQ j) (suffixLaw q S F))]
  simp only [mark, suffixLaw_proj hq _ hF, residueReduction_intCast]

theorem clock_proj (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256)
    (hq : curQ j ≤ q) (hF : ForecastTest F) (h25 : j ≠ 25 := by omega) :
    clock A α t j (waitAvg (q - curQ j) F) =
      booked A α t j + ∑ S ∈ window j, residueAvg q (fun x =>
        hist A α t j q S x * proj (curQ j) (suffixLaw q S F) x) := by
  rw [← span_old h25]
  exact clock_proj_span hA α t hj hq hF

theorem mark_as_branches (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) (F : ℕ → ℝ) :
    mark A α t j F = ∑ u ∈ family A j, scale * α u * branch t (curQ j) u F := by
  exact sum_congr rfl fun u _ => by rw [branch, mul_assoc (scale * α u)]

theorem mark_next_le (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hs : 25 ≤ j) (hj : j < 256) (hF : ForecastTest F) :
    mark A α t (j + 1) F ≤ ∑ u ∈ family A j, scale * α u * branch t (nextQ j) u F := by
  rw [mark_as_branches, family_sum hA hs hj.le]
  refine sum_le_sum fun u hu => ?_
  have hv (v : BWord) (hv : v ∈ block j u.length) :
      ones v = d (j + 1) - d j ∧ v.getLast? = some true :=
    ⟨(mem_block.mp hv).1, (mem_block.mp hv).2.1⟩
  have hb := branch_cut hF t (curQ (j + 1)) u hv
  rw [Nat.add_comm (d (j + 1) - d j), ← next_add hj] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (mul_nonneg scale_pos.le (hα j hj.le u hu).1))
  rw [mul_sum]
  exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hm j hj u hu v hv) scale_pos.le)
    (branch_nonneg hF _ _ _)

private theorem branch_sum_complement (A : Finset BWord) (α : BWord → ℝ) (t j q : ℕ)
    (hF : ForecastTest F) (hG : ForecastTest G) (he : ∀ S, F S + G S = 1) :
    (∑ u ∈ family A j, scale * α u * branch t q u F) +
      (∑ u ∈ family A j, scale * α u * branch t q u G) =
      (∑ u ∈ family A j, scale * α u * continuation t q u) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← mul_add, branch_complement hF hG t q u he, branch, suffixLaw_one, continuation]

theorem mark_complement (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) (hl : 30 ≤ j)
    (hF : ForecastTest F) (hG : ForecastTest G) (he : ∀ S, F S + G S = 1) :
    mark A α t j F + mark A α t j G = M A α t j := by
  rw [mark_as_branches, mark_as_branches, branch_sum_complement A α t j _ hF hG he, M,
    look_zero hl]
  simp only [value_zero]

theorem clock_next_le (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hl : 30 ≤ j) (hj : j < 256) (hF : ForecastTest F) :
    booked A α t j + (∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * suffixLaw (nextQ j) S F x)) ≤
      clock A α t (j + 1) F +
        ((∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
          hist A α t j (nextQ j) S x * refDensity (nextQ j) x)) -
          (M A α t (j + 1) + drops A α t j)) := by
  let G := fun S => 1 - F S
  have hG : ForecastTest G := by
    intro S
    exact ⟨sub_nonneg.mpr (hF S).2, sub_le_self _ (hF S).1⟩
  have he (S : ℕ) : F S + G S = 1 := by unfold G; ring
  have hb : booked A α t (j + 1) = booked A α t j + drops A α t j := sum_range_succ _ _
  have h₁ := branch_sum_complement A α t j (nextQ j) hF hG he
  have h₂ := mark_complement A α t (show 30 ≤ j + 1 by omega) hF hG he
  have h₃ := mark_next_le hA hα hm t (by omega) hj hG
  rw [clock, hb, hist_pair_sum hA α t hj.le (nextQ j) (fun S => suffixLaw (nextQ j) S F),
    hist_pair_sum hA α t hj.le (nextQ j) (fun _ => refDensity (nextQ j))]
  simp only [branch, continuation, mul_assoc] at h₁ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem clock_scaled {A : Finset CollatzPosDens.Level.FixedTime.BWord}
    {α : CollatzPosDens.Level.FixedTime.BWord → ℝ} {t j : ℕ} {a : ℝ} {G : ℕ → ℝ}
    (hα : Weighted A α) (hj : j ≤ 256) (hb : 0 ≤ booked A α t j) (ha : a ≤ 1)
    (hF : ForecastTest F) (hG : ForecastTest G) (h : ∀ i, a * F i ≤ G i) :
    a * clock A α t j F ≤ clock A α t j G := by
  rw [clock, clock, mul_add, mark, mark, mul_sum]
  refine add_le_add (sum_le_sum fun u hu => ?_) (mul_le_of_le_one_left hb ha)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (suffixLaw_scaled hF hG h _ _ _)
    (mul_nonneg (mul_nonneg (by unfold scale; positivity) (hα j hj _ hu).1) (rawTerm_nonneg _ _))

theorem mark_window {j : ℕ} (hq : 0 < curQ j) (K t : ℕ)
    (A : Finset BWord) (α : BWord → ℝ) :
    mark A α t j (clockWindow K) =
      ∑ u ∈ family A j, scale * α u * ∑ v ∈ central (curQ j) K u.length, rawTerm t (u ++ v) := by
  refine sum_congr rfl fun u _ => ?_
  rw [mul_assoc (scale * α u),append_window hq]

end Mark

section Debit

variable {j q t : ℕ} {A : Finset BWord} {α : BWord → ℝ}

private theorem test_deletion {f g a : ResidueGroup q → ℝ}
    (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 0.376) (h : ∀ x, g x ≤ f x) :
    |residueAvg q (fun x => a x * f x) - residueAvg q (fun x => a x * g x)| ≤
      0.376 * (residueAvg q f - residueAvg q g) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (residueAvg_mono (fun x =>
    mul_le_mul_of_nonneg_left (h x) (ha x).1))), ← residueAvg_sub, ← residueAvg_sub]
  refine (residueAvg_mono (g := fun x => 0.376 * (f x - g x)) ?_).trans_eq ?_
  · intro x
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (ha x).2 (sub_nonneg.mpr (h x))
  · rw [residueAvg_def, residueAvg_def, ← mul_sum, mul_left_comm]

theorem deletion_loss (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t) (hs : 25 ≤ j) (hj : j < 256) (h25 : j ≠ 25 := by omega) :
    |(∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * law j (look j) (nextQ j) S x)) -
      (M A α t (j+1) + drops A α t j)| ≤ endpointCost j := by
  have hlo : look j ≤ 1 + look (j+1) := by unfold look; omega
  have hhi : 1 + look (j+1) ≤ 3 := by have := look_le (j+1); omega
  have hq : d (j + (1 + look (j+1))) - d j ≤ nextQ j :=
    Nat.sub_le_sub_right (d_le (j := j+4) (by omega) (by omega)) _
  have h₀ : j + (1 + look (j+1)) ≤ 259 := by omega
  have h₁ : j + look j ≤ 259 := by omega
  rw [M_next_hist hA α t hs hj h25, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (window_debit hj))
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hh (x : ResidueGroup (nextQ j)) : 0 ≤ hist A α t j (nextQ j) S x ∧
      hist A α t j (nextQ j) S x ≤ 0.376 :=
    ⟨hist_nonneg hα hj.le _ _ S x, hist_cap hA hα ht hj le_rfl S x⟩
  have h := test_deletion hh (law_anti hlo h₀ hq S)
  rwa [law_mean h₁ ((q_look hj.le).trans (cur_le_next hj)), law_mean h₀ hq] at h

theorem error_total (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t) (hs : 25 ≤ j)
    (hj : j < 256) (hp : ErrorPrice j) (h25 : j ≠ 25 := by omega) :
    |total A α t (j+1) - total A α t j| ≤
      forecastE j * √(B A α t j) + forecastF j := by
  obtain ⟨E, b, he, hc, hr⟩ := hp
  rw [total_diff]
  have hd := deletion_loss hA hα ht hs hj h25
  refine error_step (cur_le_next hj) (fun S _ x =>
    ⟨hist_nonneg hα hj.le t (nextQ j) S x, hist_cap hA hα ht hj le_rfl S x⟩)
    he (B_hist hA α t hj.le (nextQ j)) (M_hist hA α t hj) ?_ hc
    ((add_le_add_right hd _).trans hr)
  rw [sub_sub_cancel]

end Debit

section Late

attribute [local irreducible] family central lateCentral

variable {A : Finset BWord} {α : BWord → ℝ} {t k : ℕ}

theorem booked_zero (hm : Inherited A α) (t : ℕ) {j : ℕ} (hj : j ≤ 256) :
    booked A α t j = 0 :=
  sum_eq_zero fun _ hk => drops_zero hm t ((mem_range.mp hk).trans_le hj)

private theorem reset_date (hk : k ∈ ({0, 11798941, 26258555, 38539885} : Finset ℕ)) :
    ∃ j, 243 ≤ j ∧ j ≤ 246 ∧ k = d (j + 3) - d 246 := by
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨243, by decide +kernel⟩
  · exact ⟨244, by decide +kernel⟩
  · exact ⟨245, by decide +kernel⟩
  · exact ⟨246, by decide +kernel⟩

theorem reset_upper (hA : Seed A) (hu : ∀ j, 243 ≤ j → j ≤ 246 → total A (fun _ => 1) t j ≤ 100)
    (hk : k ∈ ({0, 11798941, 26258555, 38539885} : Finset ℕ)) :
    3 * 2 ^ 65 * ∑ u ∈ family A 246, lateRaw t k u ≤ 100 := by
  obtain ⟨j, hl, hh, he⟩ := reset_date hk
  have hm := inherited_decreasing (one_inherited A)
  have h := through_date hA (one_weighted A) hm t (by omega) (j := j) (n := 246 - j)
    (by omega) (by omega) (by rw [look_zero (by omega)]; exact Nat.zero_le _)
  rw [Nat.add_sub_of_le hh, ← he] at h
  refine le_trans ?_ ((h.trans (M_le_total hm t (by omega))).trans (hu j hl hh))
  rw [mul_sum]
  refine sum_le_sum fun u _ => ?_
  change scale * continuation t k u ≤ scale * 1 * continuation t k u
  rw [mul_one]

theorem reset_central (hα : Weighted A α) (hm : Inherited A α)
    (hl : 0.004 ≤ clock A α t 246 (clockWindow 249848476)) :
    0.004 ≤ 3 * 2 ^ 65 *
      ∑ u ∈ family A 246, ∑ v ∈ lateCentral u.length, rawTerm t (u ++ v) := by
  have hq : curQ 246 = 38539885 := by decide +kernel
  have hp : 0 < curQ 246 := by rw [hq]; decide
  rw [clock, booked_zero hm t (by decide), add_zero, mark_window hp, hq] at hl
  change 0.004 ≤ scale * _
  rw [mul_sum]
  refine hl.trans (sum_le_sum (s := family A 246) fun u hu => ?_)
  rw [central_eq_lateCentral]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right scale_pos.le (hα 246 (by decide) u hu).2)
    (sum_nonneg fun _ _ => rawTerm_nonneg _ _)

theorem late_input {ξ : ℝ} (hA : SeedAt ξ A) (hα : Weighted A α) (hm : Inherited A α)
    (hu : ∀ j, 243 ≤ j → j ≤ 246 → total A (fun _ => 1) t j ≤ 100)
    (hl : 0.004 ≤ clock A α t 246 (clockWindow 249848476)) :
    LateInput ξ t (family A 246) := by
  refine ⟨?_, fun _ hk => reset_upper ⟨ξ,hA⟩ hu hk, reset_central hα hm hl⟩
  intro u hu'
  obtain ⟨ho,he,hw⟩ := family_shape_old (j := 246) ⟨ξ,hA⟩ (by decide) hu' (by decide)
  obtain ⟨_,_,_,_,hd,_,_,_,hlo,hhi⟩ := end_dates
  rw [mem_window, hd, hlo, hhi] at hw
  rw [hd] at ho
  exact ⟨ho,he,by omega,hw.2,family_offset (j := 246) hA (by decide) hu'⟩

end Late

#print axioms delay_total
#print axioms hist_cap
#print axioms M_next_hist
#print axioms clock_proj
#print axioms clock_next_le
#print axioms clock_scaled
#print axioms error_total
#print axioms late_input

end CollatzLocal.Narrow.DensityRoute.Port.Restart
end
