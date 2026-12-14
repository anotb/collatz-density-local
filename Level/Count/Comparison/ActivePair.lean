module

public import Level.Count.Comparison.ActiveGrid
public import Level.Count.Comparison.ActiveLaw
public import Level.Count.Comparison.ActiveSpacing
public import Level.Count.Comparison.ActiveProjection
public import Level.Count.Selection.SelectRestrict
public import Level.Count.Selection.SelectScore
public import Level.Count.Forecast.ForecastEarly
public import Level.Count.Comparison.LateWindow

/-!
# Active forecasts from the native address through the late reset

For the three-date delay, compare the retained descendants to an
earlier forecast on the same words. For changes of horizon, pair both
forecasts with the same duration and residue histogram. At the first
and last dates these identities specialize to the native projections
and the four late inputs.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Active

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five

/-!
## Three-generation delay for active and booked mass

A descendant at the forecast horizon has satisfied every restriction
already imposed at the earlier date. Extra windows and smaller weights
only decrease its contribution. The same comparison bounds the future
mass of the retained family at any intervening date.
-/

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

@[simp] theorem total_zero (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) :
    total A α t 0 = M A α t 0 := by simp [total, booked]

theorem descendants_le (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hi : i ≤ n) (hj : j + n ≤ 256) (hq : d (j + n) - d j ≤ q) :
    (∑ w ∈ family A (j + n), scale * α w * continuation t (q - (d (j + n) - d j)) w) ≤
      ∑ u ∈ family A j, scale * α u * value t j i q u := by
  have h₀ : j + n ≤ 259 := by omega
  rw [family_sum_add hA hj]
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
    (t : ℕ) (hj : j < 254) : B A α t (j + 3) ≤ M A α t j := by
  have h := descendants_le hA hα hm t (j := j) (n := 3) ((look_le j).trans (by decide))
    (by omega) (q := curQ j) le_rfl
  simpa only [B, M, curQ, Nat.sub_self, continuation_zero] using h

theorem delay_total (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hj : j < 254) : B A α t (j + 3) ≤ total A α t j :=
  (delay hA hα hm t hj).trans (M_le_total hm t (by omega))

theorem through_date (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hj : j + n ≤ 256) (hn : n ≤ 3) (hl : look j ≤ n) :
    (∑ u ∈ family A (j + n), scale * α u * continuation t (d (j + 3) - d (j + n)) u) ≤
      M A α t j := by
  have h₀ := d_le (Nat.le_add_right j n) (by omega)
  have h₁ := d_le (i := j + n) (j := j + 3) (by omega) (by omega)
  have he : curQ j - (d (j + n) - d j) = d (j + 3) - d (j + n) := by unfold curQ; omega
  rw [← he]
  exact descendants_le hA hα hm t hl hj (by unfold curQ; omega)

theorem raw_initial (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hi : i ≤ 256) :
    B A α t i ≤ ∑ u ∈ A, scale * α u * continuation t (d i - d 0) u := by
  have h := descendants_le hA hα hm t (j := 0) (n := i) (Nat.zero_le _)
    (by omega) (q := d (0+i) - d 0) le_rfl
  simpa only [Nat.zero_add, Nat.sub_self, family, continuation_zero, value_zero, B] using h

theorem M_next (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j < 256) :
    M A α t (j + 1) + drops A α t j =
      ∑ u ∈ family A j, scale * α u * value t j (1 + look (j + 1)) (nextQ j) u := by
  have hl := look_le (j + 1)
  have hq : d (j+(look (j + 1) + 1)) - d j ≤ nextQ j :=
    Nat.sub_le_sub_right (d_le (j := j + 4) (by omega) (by omega)) _
  rw [M, drops, family_sum hA hj.le, ← sum_add_distrib, Nat.add_comm 1 (look (j + 1))]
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

private theorem offset_at (hA : Seed A) (hj : j ≤ 256) (hu : u ∈ family A j) :
    59 / 64 ≤ (boff u : ℝ) ∧
      (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 79 + j / 2 ^ 100 := by
  induction j generalizing u with
  | zero =>
    rw [family] at hu
    simpa using (hA u hu).2.2.2.2
  | succ j ih =>
    obtain ⟨w, hw, v, hv, rfl⟩ := mem_family.mp hu
    obtain ⟨hl, hh⟩ := ih (by omega) hw
    obtain ⟨ho, _, hs⟩ := family_shape hA (by omega) hw
    have hup := block_offset hj hs ho (mem_block.mp hv).1
    have hn : (0 : ℝ) ≤ bwt w * (boff v : ℝ) :=
      mul_nonneg (Rat.cast_nonneg.mpr (bwt_pos w).le) (Rat.cast_nonneg.mpr (boff_nonneg v))
    rw [boff_append, Rat.cast_add, Rat.cast_mul, Nat.cast_succ]
    exact ⟨hl.trans (le_add_of_nonneg_right hn), by linarith only [hh,hup]⟩

theorem family_offset (hA : Seed A) (hj : j ≤ 256) (hu : u ∈ family A j) :
    59 / 64 ≤ (boff u : ℝ) ∧ (boff u : ℝ) ≤ 59 / 64 + 1 / 2 ^ 67 + 1 / 2 ^ 78 := by
  obtain ⟨hl, hh⟩ := offset_at hA hj hu
  have hj' : (j : ℝ) ≤ 256 := by exact_mod_cast hj
  exact ⟨hl, by linarith only [hh,hj']⟩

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

theorem hist_pair_sum (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256)
    (q : ℕ) (f : ℕ → ResidueGroup q → ℝ) :
    (∑ S ∈ window j, residueAvg q (fun x => hist A α t j q S x * f S x)) =
      ∑ u ∈ family A j, scale * α u * rawTerm t u *
        f u.length ((bsrc u t).num : ResidueGroup q) := by
  rw [← sum_fiberwise_of_maps_to (s := family A j) (t := window j) (g := List.length)
    (fun _ h => (family_shape hA hj h).2.2)]
  refine sum_congr rfl fun S _ => ?_
  rw [hist_pair]
  exact sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]

theorem B_hist (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256) (q : ℕ) :
    B A α t j = ∑ S ∈ window j, residueAvg q (hist A α t j q S) := by
  simpa only [B, mul_one] using (hist_pair_sum hA α t hj q (fun _ _ => 1)).symm

theorem row_spaced (hA : Seed A) (ht : 1 ≤ t) (hj : j < 256) (hq : q ≤ nextQ j)
    (hs : S ∈ window j) :
    Spaced q (0.376 / scale) t ((family A j).filter fun u => u.length = S) := by
  refine odd_strip_spaced (b := 59 / 64) (a := 1 / 2 ^ 67 + 1 / 2 ^ 78)
    (D := d j) (S := S) ht (by positivity) ?_ ?_
  · intro w hw
    obtain ⟨hw, hl⟩ := mem_filter.mp hw
    obtain ⟨ho, he, _⟩ := family_shape hA hj.le hw
    obtain ⟨ha, hb⟩ := family_offset hA hj.le hw
    exact ⟨hl, ho, he, ha, by rwa [← add_assoc]⟩
  · unfold scale
    linarith only [packing hj hq hs]

theorem hist_cap (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t)
    (hj : j < 256) (hq : q ≤ nextQ j) (S : ℕ) (x : ResidueGroup q) :
    hist A α t j q S x ≤ 0.376 := by
  by_cases hs : S ∈ window j
  · let f : ResidueGroup q → ℝ := fun y => if y = x then 1 else 0
    have hf (y : ResidueGroup q) : 0 ≤ f y := by unfold f; split <;> norm_num
    have hsp := row_spaced hA ht hj hq hs f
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

/-!
## Common histograms for the two horizons

At the old horizon the continuation is projected to its old precision.
At the new horizon we keep all newly imposed windows and add the
branches booked at this step. Both pair with the same parent histogram.
-/

section Pair

variable {A : Finset BWord} {j n q m : ℕ}

theorem law_proj (hm : m ≤ q) (hj : j + n ≤ 259) (hn : d (j + n) - d j ≤ m)
    (S : ℕ) (x : ResidueGroup q) :
    proj m (law j n q S) x = law j n m S (residueReduction hm x) := by
  unfold law
  rw [proj_sum m (tails j n S) (fun v => bT q (q - ones v) v (refDensity (q - ones v)))]
  refine sum_congr rfl fun v hv => ?_
  have h₀ : ones v ≤ m := (tails_count hj hv).trans_le hn
  have h₁ : m - ones v + ones v ≤ m := by rw [Nat.sub_add_cancel h₀]
  rw [proj_bT_total hm le_rfl h₀, bT, dite_eq_left (h₁.trans hm), bT, dite_eq_left h₁,
    residueReduction_residueReduction]

theorem M_hist (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j < 256) :
    M A α t j = ∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * proj (curQ j) (law j (look j) (nextQ j) S) x) := by
  rw [hist_pair_sum hA α t hj.le (nextQ j)
    (fun S => proj (curQ j) (law j (look j) (nextQ j) S))]
  refine sum_congr rfl fun u _ => ?_
  have hl := look_le j
  rw [law_proj (cur_le_next hj) (by omega) (q_look hj.le), residueReduction_intCast, value,
    ← mul_assoc (scale * α u)]

theorem M_next_hist (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j < 256) :
    M A α t (j + 1) + drops A α t j = ∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
      hist A α t j (nextQ j) S x * law j (1 + look (j + 1)) (nextQ j) S x) := by
  rw [M_next hA α t hj, hist_pair_sum hA α t hj.le (nextQ j)
    (law j (1 + look (j + 1)) (nextQ j))]
  exact sum_congr rfl fun u _ => by rw [value, ← mul_assoc (scale * α u)]

theorem mark_hist (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (hj : j ≤ 256) (F : ℕ → ℝ) :
    mark A α t j F = ∑ S ∈ window j, residueAvg (curQ j)
      (fun x => hist A α t j (curQ j) S x * suffixLaw (curQ j) S F x) :=
  (hist_pair_sum hA α t hj (curQ j) (fun S => suffixLaw (curQ j) S F)).symm

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192

theorem fine_at (hA : Seed A) (α : BWord → ℝ) (t : ℕ) :
    fine A α t = ∑ u ∈ A, scale * α u * continuation t 356 u := by
  refine sum_congr rfl fun u hu => ?_
  have h : 356 + ones u ≤ 2400 := by rw [(hA _ hu).1]
  have he := bT_intCast h (refDensity 356) (t : ℤ)
  push_cast at he
  rw [he, continuation]
  simp only [rawTerm, ite_mul, zero_mul]

theorem fine_proj (hA : Seed A) (α : BWord → ℝ) (t : ℕ) (m : ℕ) (hm : m ≤ 356) :
    proj (m + 2044) (fine A α) t = ∑ u ∈ A, scale * α u * continuation t m u := by
  unfold fine
  rw [proj_sum (m + 2044) A (fun w x => scale * α w * bT 2400 356 w (refDensity 356) x)]
  refine sum_congr rfl fun u hu => ?_
  have h : 356 + ones u ≤ 2400 := by rw [(hA _ hu).1]
  have h' : m + ones u ≤ 2400 := by omega
  have he := bT_intCast h' (refDensity m) (t : ℤ)
  push_cast at he
  rw [proj_const_mul, ← (hA u hu).1, proj_bT_ref hm h]
  simp only [he, continuation, rawTerm, ite_mul, zero_mul]

end Pair

/-!
## From the native score to the scalar forecast comparisons

The unrestricted initial forecasts give upper bounds for the first
three raw masses. The entrance cost of the two additional windows
is bounded using the same parent histogram at depth 356.
-/

section Start

set_option exponentiation.threshold 2500
set_option maxRecDepth 8192

variable {A : Finset BWord} {α β : BWord → ℝ} {t i q : ℕ}

theorem first_q : curQ 0 = 356 := by decide +kernel

theorem first_size : (window 0).card = 136 := by
  rw [card_window (by decide)]
  decide +kernel

theorem fine_congr (he : ∀ u ∈ A, α u = β u) : fine A α = fine A β := by
  funext x
  exact sum_congr rfl fun u hu => by rw [he u hu]

theorem initial_hist (hA : Seed A) (α : BWord → ℝ) (t q : ℕ) :
    (∑ u ∈ A, scale * α u * continuation t q u) =
      ∑ S ∈ window 0, residueAvg q (fun x => hist A α t 0 q S x * refDensity q x) := by
  rw [hist_pair_sum hA α t (by decide : 0 ≤ 256) q (fun _ => refDensity q), family]
  exact sum_congr rfl fun u _ => by rw [continuation, ← mul_assoc (scale * α u)]

theorem initial_cap (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t) (hq : q ≤ nextQ 0) :
    (∑ u ∈ A, scale * α u * continuation t q u) ≤ 0.376 * 136 := by
  rw [initial_hist hA α t]
  calc
    _ ≤ ∑ _S ∈ window 0, (0.376 : ℝ) := by
      refine sum_le_sum fun S _ => ?_
      refine (residueAvg_mono (g := fun x => 0.376 * refDensity q x) fun x =>
        mul_le_mul_of_nonneg_right (hist_cap hA hα ht (by decide) hq S x)
          (refDensity_nonneg _ _)).trans_eq ?_
      rw [select_avg_scale, residueAvg_refDensity, mul_one]
    _ = _ := by rw [sum_const, first_size, nsmul_eq_mul]; norm_num

private theorem projected_cap (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (ht : 1 ≤ t) : proj 2044 (fine A α) t ≤ 0.376 * 136 := by
  have he : fine A (extendWeight A α) = fine A α :=
    fine_congr (fun u hu => extendWeight_eq hA α hu (List.prefix_refl _))
  change proj (0 + 2044) (fine A α) t ≤ _
  rw [← he, fine_proj hA (extendWeight A α) t 0 (by decide)]
  exact initial_cap hA (extendWeight_weighted hA hα) ht (Nat.zero_le _)

private theorem restrict_cap (F : ResidueGroup 2400 → ℝ)
    (hF : ∀ t : ℕ, 1 ≤ t → proj 2044 F t ≤ 0.376 * 136)
    (x : ResidueGroup 2359) : proj 2003 (restrictNative F) x ≤ 0.376 * 136 := by
  exact (proj_restrictNative 2003 F x).trans_le
    (hF (23967703934892055739 + 3 ^ 41 * x.val)
      (le_trans (by decide : 1 ≤ 23967703934892055739) (Nat.le_add_right _ _)))

theorem native_cap (hA : Seed A) (hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1)
    (x : ResidueGroup 2359) : proj 2003 (restrictNative (fine A α)) x ≤ 0.376 * 136 :=
  restrict_cap (fine A α) (fun _ ht => projected_cap hA hα ht) x

theorem raw_proj (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (t : ℕ) (hi : i ≤ 3) : B A α t i ≤ proj (d i) (fine A α) t := by
  have hs := d_le (Nat.zero_le i) (by omega)
  have he := d_le hi (by decide)
  obtain ⟨h₀, _, _, h₃, _⟩ := start_dates
  rw [show d i = d i - d 0 + 2044 by omega, fine_proj hA α t _ (by omega)]
  exact raw_initial hA hα hm t (by omega)

theorem first_hist (hA : Seed A) (α : BWord → ℝ) (t : ℕ) :
    M A α t 0 = ∑ S ∈ window 0, residueAvg 356
      (fun x => hist A α t 0 356 S x * law 0 2 356 S x) := by
  rw [M, first_q, show look 0 = 2 by decide,
    hist_pair_sum hA α t (by decide : 0 ≤ 256) 356 (law 0 2 356)]
  exact sum_congr rfl fun u _ => by rw [value, ← mul_assoc (scale * α u)]

theorem first_le_fine (hA : Seed A) (hα : Weighted A α) (t : ℕ) :
    M A α t 0 ≤ fine A α t := by
  rw [fine_at hA α t, M, family, first_q]
  refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg scale_pos.le (hα 0 (by decide) _ hu).1)
  exact value_le_ref (by decide +kernel) (by decide +kernel) _ _

private theorem average_law {j n : ℕ} (hj : j + n ≤ 259) (hn : d (j + n) - d j ≤ q)
    (S : ℕ) : residueAvg q (law j n q S) = bmass (tails j n S) :=
  residueAvg_sum_bT_refDensity (tails j n S) (fun _ hv => (tails_count hj hv).trans_le hn)

theorem first_loss (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t)
    (hd : 0.376 * (∑ S ∈ window 0, (1 - bmass (tails 0 2 S))) ≤ 0.745) :
    fine A α t ≤ M A α t 0 + 0.745 := by
  rw [← sub_le_iff_le_add', fine_at hA α t, initial_hist hA α t, first_hist hA α t,
    ← sum_sub_distrib]
  refine le_trans ?_ hd
  rw [mul_sum]
  have hq : 356 ≤ nextQ 0 := first_q.symm.trans_le (cur_le_next (by decide))
  have hd' : d (0 + 2) - d 0 ≤ 356 := by decide +kernel
  refine sum_le_sum fun S _ => ?_
  rw [← residueAvg_sub]
  refine (residueAvg_mono (g := fun x => 0.376 * (refDensity 356 x - law 0 2 356 S x))
    fun x => ?_).trans_eq ?_
  · rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (hist_cap hA hα ht (by decide) hq S x)
      (sub_nonneg.mpr (law_le_ref (by decide) hd' S x))
  rw [select_avg_scale, residueAvg_sub, residueAvg_refDensity]
  rw [average_law (j := 0) (n := 2) (by decide) hd' S]

theorem first_cap (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t) :
    M A α t 0 ≤ 52 := by
  refine (first_le_fine hA hα t).trans ?_
  rw [fine_at hA α t]
  exact (initial_cap hA hα ht (first_q.symm.trans_le (cur_le_next (by decide)))).trans
    (by norm_num)

theorem raw_cap (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α)
    (ht : 1 ≤ t) (hi : i < 3) : B A α t i ≤ 100 := by
  have hd := d_le hi.le (by decide)
  have hq : d i - d 0 ≤ nextQ 0 :=
    (Nat.sub_le_sub_right hd _).trans (cur_le_next (by decide))
  exact (raw_initial hA hα hm t (by omega : i ≤ 256)).trans
    ((initial_cap hA hα ht hq).trans (by norm_num))

theorem total_cap (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t) :
    total A α t 0 ≤ 52 := by rw [total_zero]; exact first_cap hA hα ht

theorem early (hA : Seed A) (hα : Weighted A α) (hm : Decreasing A α) (t : ℕ)
    (hstep : ∀ j < 144, |total A α t (j + 1) - total A α t j| ≤
      forecastE j * Real.sqrt (B A α t j) + forecastF j) :
    ForecastEarly (total A α t) (B A α t) :=
  ⟨fun _ hj => delay_total hA hα hm t hj, hstep⟩

end Start

/-!
## The reset family at generation 246

The four unrestricted upper estimates come from four different
forecasts. The lower estimate uses the central time test and discards
the fractional entrance weights after the comparison.
-/

section Late

attribute [local irreducible] family central lateCentral

variable {A : Finset BWord} {α : BWord → ℝ} {t k : ℕ}

theorem one_weighted (A : Finset BWord) : Weighted A (fun _ => 1) :=
  fun _ _ _ _ => ⟨zero_le_one, le_rfl⟩

theorem one_inherited (A : Finset BWord) : Inherited A (fun _ => 1) :=
  fun _ _ _ _ _ _ => rfl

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
  have h := through_date hA (one_weighted A) hm t (j := j) (n := 246 - j)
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

theorem late_input (hA : Seed A) (hα : Weighted A α) (hm : Inherited A α)
    (hu : ∀ j, 243 ≤ j → j ≤ 246 → total A (fun _ => 1) t j ≤ 100)
    (hl : 0.004 ≤ clock A α t 246 (clockWindow 249848476)) :
    LateInput t (family A 246) := by
  refine ⟨?_, fun _ hk => reset_upper hA hu hk, reset_central hα hm hl⟩
  intro u hu'
  obtain ⟨ho,he,hw⟩ := family_shape (j := 246) hA (by decide) hu'
  obtain ⟨_,_,_,_,hd,_,_,_,hlo,hhi⟩ := end_dates
  rw [mem_window, hd, hlo, hhi] at hw
  rw [hd] at ho
  exact ⟨ho,he,by omega,hw.2,family_offset (j := 246) hA (by decide) hu'⟩

end Late

end CollatzLocal.Narrow.Active
end
