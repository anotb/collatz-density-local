module

public import Level.Count.Comparison.ErrorPack
public import Level.Count.Comparison.ErrorCount
public import Level.Count.Base.GateBatchRead
public import Level.Five.HeadClip
public import Level.Five.ParentPair

/-!
# From packed digits to the analytic inequalities

The third digit tracks twice the offset. Separating that term from
the diagonal permits either sign for 3^n / 2^H - 1. The fourth digit
records the cumulative first-hit mass.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Pack
open Finset CollatzPosDens.Level.FixedTime Five

variable {c h i : ℕ}

def Upper (x : Row) (p b a t : ℝ) : Prop :=
  p * scale ≤ x.p ∧ b * scale ≤ x.b ∧
  (a - p) * scale ≤ x.y ∧ t * scale ≤ x.t

private theorem half_bound (x y : ℕ) :
    (x : ℝ) + y ≤ 2 * (half (x + y) : ℝ) := by
  exact_mod_cast (by unfold half; omega : x + y ≤ 2 * half (x + y))

private theorem quarter_bound (x y : ℕ) :
    (x : ℝ) + 3 * y ≤ 4 * (half (half (x + 3 * y)) : ℝ) := by
  exact_mod_cast (by unfold half; omega : x + 3 * y ≤ 4 * half (half (x + 3 * y)))

private theorem edge_real (hi : i ≤ 10000) (c h : ℕ) :
    i < edge c h ↔ (3 : ℝ) ^ i < 2 ^ c * 2 ^ h := by
  rw [edge_iff hi, mul_comm, ← pow_add]
  norm_cast

private theorem advance_upper {x z : Row} {p b a t p' b' a' t' : ℝ}
    (hx : Upper x p b a t) (hz : Upper z p' b' a' t')
    (hi : i ≤ 10000) (c h : ℕ) :
    Upper (step (edge c h) i x z)
      (if (3 : ℝ) ^ i < 2 ^ c * 2 ^ h then (p + p') / 2 else 0)
      (if (3 : ℝ) ^ i < 2 ^ c * 2 ^ h then (b + 3 * b') / 4 else 0)
      (if (3 : ℝ) ^ i < 2 ^ c * 2 ^ h then (a + a' + b') / 2 else 0)
      (t + ((p + p') / 2 - if (3 : ℝ) ^ i < 2 ^ c * 2 ^ h then (p + p') / 2 else 0)) := by
  obtain ⟨hp, hb, ha, ht⟩ := hx
  obtain ⟨hp', hb', ha', _⟩ := hz
  have he := half_bound x.p z.p
  have hf := quarter_bound x.b z.b
  have hg := half_bound (x.y + z.y) z.b
  rw [Nat.cast_add] at hg
  by_cases hc : i < edge c h
  · simp only [step, hc, (edge_real hi c h).mp hc, ↓reduceIte, sub_self, add_zero, Upper]
    exact ⟨by linarith only [hp, hp', he], by linarith only [hb, hb', hf],
      by linarith only [ha, ha', hb', hg], ht⟩
  · have hn := mt (edge_real hi c h).mpr hc
    simp only [step, hc, hn, ↓reduceIte, sub_zero, Upper, Nat.cast_zero, Nat.cast_add, zero_mul]
    exact ⟨le_rfl, le_rfl, le_rfl, by linarith only [ht, hp, hp', he]⟩

theorem cell_upper (hc : 0 < c) (h : ℕ) (hi : i ≤ 10000) :
    Upper (cell c h i) (HeadRow.p (2 ^ c) h i) (HeadRow.b (2 ^ c) h i)
      (HeadRow.a (2 ^ c) h i) (HeadRow.hitP (2 ^ c) h i) := by
  induction h generalizing i with
  | zero =>
    have hp : (1 : ℝ) < 2 ^ c := one_lt_pow₀ (by norm_num) hc.ne'
    obtain ⟨h₁,h₂,h₃⟩ := HeadRow.initial hp i
    rw [h₂, h₃, h₁, HeadRow.hitP_eq, cell]
    split <;> simp [Upper, init, empty]
  | succ h ih =>
    let B : ℝ := 2 ^ c
    have hz : Upper (prev (cell c h) i) (HeadRow.prev (HeadRow.p B h) i)
        (HeadRow.prev (HeadRow.b B h) i) (HeadRow.prev (HeadRow.a B h) i)
        (HeadRow.prev (HeadRow.hitP B h) i) := by
      cases i with
      | zero => simp [Upper, prev, HeadRow.prev, empty]
      | succ i => exact ih (by omega)
    rw [cell, HeadRow.hitP_step, HeadRow.p_step, HeadRow.b_step, HeadRow.a_step]
    exact advance_upper (ih hi) hz hi c (h + 1)

theorem packed_upper (hc : 0 < c) (hh : h ≤ 10000) (hi : i ≤ h) :
    Upper (readHead (packed c h) i) (HeadRow.p (2 ^ c) h i) (HeadRow.b (2 ^ c) h i)
      (HeadRow.a (2 ^ c) h i) (HeadRow.hitP (2 ^ c) h i) := by
  rw [read_packed c hh hi]
  exact cell_upper hc h (hi.trans hh)

theorem moment_le (hc : 0 < c) (hh : h ≤ 10000) (hi : i ≤ h)
    {V : Finset BWord} (hv : V ⊆ safeHeads (2 ^ c) h) (n : ℕ) :
    countMoment n h V i ≤
      let x := readHead (packed c h) i
      ((x.y : ℝ) + 3 ^ n / 2 ^ h * x.p) / scale := by
  have hp := packed_upper hc hh hi
  refine (HeadRow.moment_bound hv n i).trans ?_
  dsimp only
  apply (le_div_iff₀ (by unfold scale; positivity : (0 : ℝ) < scale)).mpr
  have he := mul_le_mul_of_nonneg_left hp.1
    (show (0 : ℝ) ≤ 3 ^ n / 2 ^ h by positivity)
  linarith only [he, hp.2.2.1]

theorem hit_le (hc : 0 < c) (hh : h ≤ 10000) (hi : i ≤ h) :
    HeadRow.hitP (2 ^ c) h i ≤ (readHead (packed c h) i).t / (scale : ℝ) := by
  exact (le_div_iff₀ (by unfold scale; positivity)).mpr (packed_upper hc hh hi).2.2.2

variable {l r n : ℕ}

def omitted (p l r : ℕ) :=
  (p % Batch.bound l + p / Batch.bound (r + 1)) % (Batch.base - 1)

open Batch in
private theorem high_mod (x k : ℕ) :
    x / bound k ≡ x - x % bound k [MOD base - 1] := by
  rw [bound_pow]
  have he : x - x % base ^ k = base ^ k * (x / base ^ k) := by
    have := Nat.mod_add_div x (base ^ k)
    omega
  rw [he]
  simpa only [one_mul] using (power_flat k).symm.mul_right (x / base ^ k)

open Batch in
private theorem omitted_vec {f : ℕ → ℕ} (hf : ∀ i < n, f i ≤ scale)
    (hn : n ≤ 10001) (hl : l ≤ r) :
    omitted (vec n f) l r = ∑ i ∈ range n, (if i ∈ Icc l r then 0 else f i) := by
  have hs : Fits n f := fun _ hi => (hf _ hi).trans_lt (by decide : scale < base)
  let g (i : ℕ) := if i ∈ Icc l r then 0 else f i
  have he : vec n f % bound l + (vec n f - vec n f % bound (r + 1)) = vec n g := by
    rw [trim_vec hs, trim_vec hs, vec_diff (by intro i _; split <;> omega), vec_sum]
    refine vec_congr fun i _ => ?_
    simp only [g, mem_Icc]
    split_ifs <;> omega
  have hm := (Nat.ModEq.refl (vec n f % bound l)).add (high_mod (vec n f) (r + 1))
  rw [he] at hm
  have hu : ∑ i ∈ range n, g i < base - 1 := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ => scale) ?_) ?_
    · intro i hi
      unfold g
      split
      · exact Nat.zero_le _
      · exact hf i (mem_range.mp hi)
    rw [sum_const, card_range, smul_eq_mul]
    unfold scale base
    omega
  exact (show _ = _ from hm.trans (flatten n g)).trans (Nat.mod_eq_of_lt hu)

theorem outside_eq (B : ℝ) (h l r : ℕ) :
    bmass ((safeHeads B h).filter (fun w => ones w ∉ Icc l r)) =
      ∑ i ∈ range (h + 1), if i ∈ Icc l r then 0 else HeadRow.p B h i := by
  have hi (w : BWord) (hw : w ∈ safeHeads B h) : ones w ∈ range (h + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((ones_le_length _).trans_eq (mem_safeHeads.mp hw).1))
  rw [bmass, sum_filter, ← sum_fiberwise_of_maps_to (g := ones) hi]
  refine sum_congr rfl fun i _ => ?_
  rw [HeadRow.p_mass, bmass]
  by_cases hc : i ∈ Icc l r
  · rw [ite_eq_left hc]
    exact sum_eq_zero fun w hw => ite_eq_right
      (by rw [(mem_filter.mp hw).2]; exact not_not.mpr hc)
  rw [ite_eq_right hc]
  exact sum_congr rfl fun w hw => ite_eq_left (by rw [(mem_filter.mp hw).2]; exact hc)

theorem omitted_le (hc : 0 < c) (hh : h ≤ 10000) (hl : l ≤ r) :
    bmass ((safeHeads (2 ^ c) h).filter (fun w => ones w ∉ Icc l r)) ≤
      omitted (packed c h).p l r / (2 : ℝ) ^ 48 := by
  rw [outside_eq, packed_eq c hh]
  change _ ≤ omitted (Batch.vec (h + 1) (fun i => (cell c h i).p)) l r / (2 : ℝ) ^ 48
  rw [omitted_vec (n := h + 1) (f := fun i => (cell c h i).p)
    (fun i _ => (small c h i).1) (by omega) hl, Nat.cast_sum, sum_div]
  refine sum_le_sum fun i hi => ?_
  by_cases hn : i ∈ Icc l r
  · rw [ite_eq_left hn]
    positivity
  · rw [ite_eq_right hn, ite_eq_right hn]
    apply (le_div_iff₀ (by positivity)).mpr
    have he : (2 : ℝ) ^ 48 = scale := by norm_num [scale]
    rw [he]
    exact (cell_upper hc h (by have := mem_range.mp hi; omega : i ≤ 10000)).1

private theorem exp_tail {w : ℕ} (hh : 0 < h) (hw : 16 * h ≤ w ^ 2) :
    2 * Real.exp (-2 * (w : ℝ) ^ 2 / h) ≤ 1 / 2 ^ 44 := by
  have he : -2 * (w : ℝ) ^ 2 / h ≤ -Real.log (2 ^ 45) := by
    rw [Real.log_pow, div_le_iff₀ (Nat.cast_pos.mpr hh)]
    have hp : (16 : ℝ) * h ≤ (w : ℝ) ^ 2 := by exact_mod_cast hw
    push_cast
    linarith only [hp, mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg h),
      (Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num : (0 : ℝ) ≤ 2)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at hm
  exact hm.trans (by norm_num)

theorem outside_window (B : ℝ) {w : ℕ} (hh : 0 < h) (hw : 16 * h ≤ w ^ 2) :
    bmass ((safeHeads B h).filter (fun v => ones v ∉ Icc (winLo h w) (winHi h w))) ≤
      1 / 2 ^ 44 := by
  by_cases hr : 2 * w ≤ h
  · let F := (allWords h).filter (fun v => winLo h w ≤ ones v ∧ ones v ≤ winHi h w)
    have hs : F ⊆ allWords h := filter_subset _ _
    refine le_trans ?_ ((one_sub_bmass_window_le hh hr).trans (exp_tail hh hw))
    change _ ≤ 1 - bmass F
    rw [← mass_complement hs]
    unfold bmass
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro u hu
    obtain ⟨hu, hx⟩ := mem_filter.mp hu
    exact mem_sdiff.mpr ⟨mem_allWords.mpr (mem_safeHeads.mp hu).1,
      fun hu => hx (mem_Icc.mpr (mem_filter.mp hu).2)⟩
  have hz (u : BWord) (hu : u ∈ safeHeads B h) : ones u ∈ Icc (winLo h w) (winHi h w) := by
    have hc := (ones_le_length u).trans_eq (mem_safeHeads.mp hu).1
    rw [mem_Icc]
    unfold winLo winHi
    omega
  rw [bmass, filter_false_of_mem (fun u hu => not_not.mpr (hz u hu)), sum_empty]
  positivity

end CollatzLocal.Narrow.Pack
end
