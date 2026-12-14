module

public import Level.Count.Selection.ProfileBase
public import Mathlib.Algebra.BigOperators.Field

/-!
# Layer counts on the high coordinate

At height k the density of the low inputs with more than k high addresses
can be written as an average of two-point tails. Apply Jensen once at
each height, and telescope each two-point staircase separately.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Gauss

open Finset
noncomputable section

variable {α : Type*} {F : ℝ → ℝ} {m j k : ℕ}

private def mark (j k : ℕ) : ℝ := if k < j then 1 else 0

private def tick (F : ℝ → ℝ) (m k : ℕ) := F ((k : ℝ) / m)

private def inc (F : ℝ → ℝ) (m k : ℕ) := tick F m (k + 1) - tick F m k

private theorem tick_mono (h : Shape F) (hm : 0 < m) (hjk : j ≤ k) (hk : k ≤ m) :
    tick F m j ≤ tick F m k := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm' (a : ℕ) (ha : a ≤ m) : (a : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (Nat.cast_le.mpr ha)⟩
  exact h.mono (hm' j (hjk.trans hk)) (hm' k hk)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk) hp.le)

private theorem tick_sum (h : Shape F) (hj : j ≤ m) :
    (∑ k ∈ range m, inc F m k * mark j k) = tick F m j := by
  have he : (range m).filter (fun k => k < j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun hi => ⟨hi.trans_le hj, hi⟩⟩
  simp only [mark, mul_ite, mul_one, mul_zero, ← sum_filter, he, inc]
  rw [sum_range_sub, show tick F m 0 = 0 by simp [tick, h.zero], sub_zero]

private theorem pair_mark {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (j l k : ℕ) :
    (1 - t) * mark j k + t * mark l k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold mark
  split_ifs <;> constructor <;> linarith [ht.1, ht.2]

private theorem pair_step (h : Shape F) {l : ℕ} (hjl : j ≤ l) (t : ℝ) (k : ℕ) :
    F ((1 - t) * mark j k + t * mark l k) =
      (1 - F t) * mark j k + F t * mark l k := by
  by_cases hk : k < j
  · simp [mark, hk, hk.trans_le hjl, h.one]
  by_cases hl : k < l <;> simp [mark, hk, hl, h.zero]

private theorem pair_bound (h : Shape F) (hm : 0 < m) {l : ℕ}
    (hjl : j ≤ l) (hl : l ≤ m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F (j / (m : ℝ) + (l / (m : ℝ) - j / (m : ℝ)) * t) ≤
      ∑ k ∈ range m, inc F m k * F ((1 - t) * mark j k + t * mark l k) := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  calc
    _ ≤ tick F m j + F t * (tick F m l - tick F m j) :=
      h.interval (by positivity) (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjl) hp.le)
        ((div_le_one hp).mpr (Nat.cast_le.mpr hl)) ht
    _ = (1 - F t) * (∑ k ∈ range m, inc F m k * mark j k) +
          F t * (∑ k ∈ range m, inc F m k * mark l k) := by
      rw [tick_sum h (hjl.trans hl), tick_sum h hl]
      ring
    _ = _ := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [pair_step h hjl]
      ring

private theorem Shape.layer_bound (h : Shape F) {S : Finset α} (hs : S.Nonempty)
    (hm : 0 < m) (r : α → ℕ) (hr : ∀ x ∈ S, r x ≤ m) :
    F ((∑ x ∈ S, (r x : ℝ) / m) / S.card) ≤
      ∑ k ∈ range m, inc F m k * F ((S.filter fun x => k < r x).card / (S.card : ℝ)) := by
  let s (x : α) := (r x : ℝ) / m
  let p := (∑ x ∈ S, s x) / S.card
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨T, w, t, hq, he⟩ := paired_mean S hs s p rfl
  have hw (q : α × α) (hq' : q ∈ T) := (hq q hq').2.2.2.2.2
  have hw' : ∑ q ∈ T, w q = 1 := by
    simpa only [mul_one, sub_add_cancel, sum_const, nsmul_eq_mul, div_self hn.ne'] using
      he (fun _ => 1)
  let b (k : ℕ) (q : α × α) := (1 - t q) * mark (r q.1) k + t q * mark (r q.2) k
  have hj (k : ℕ) :
      (∑ q ∈ T, w q * F (b k q)) ≤ F ((S.filter fun x => k < r x).card / (S.card : ℝ)) := by
    have hm' := h.concave.le_map_sum (p := b k) hw hw' (fun q hT =>
      pair_mark (hq q hT).2.2.2.1 _ _ _)
    simp only [smul_eq_mul] at hm'
    have he' : (∑ q ∈ T, w q * b k q) = (S.filter fun x => k < r x).card / (S.card : ℝ) := by
      simpa only [b, mark, sum_boole] using he (fun x => mark (r x) k)
    rwa [he'] at hm'
  calc
    F p = ∑ q ∈ T, w q * F p := by rw [← sum_mul, hw', one_mul]
    _ ≤ ∑ q ∈ T, w q * ∑ k ∈ range m, inc F m k * F (b k q) := by
      refine sum_le_sum fun q hT => mul_le_mul_of_nonneg_left ?_ (hw q hT)
      obtain ⟨_, hy, hxy, ht, heq, _⟩ := hq q hT
      have hr' : r q.1 ≤ r q.2 := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hp).mp hxy)
      rw [← heq]
      exact pair_bound h hm hr' (hr _ hy) ht
    _ = ∑ k ∈ range m, inc F m k * (∑ q ∈ T, w q * F (b k q)) := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun q _ => mul_left_comm _ _ _
    _ ≤ _ := sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hj k)
        (sub_nonneg.mpr (tick_mono h hm (Nat.le_succ k) (mem_range.mp hk)))

private theorem output_sum (h : Shape F) (hm : 0 < m) {z : ℝ} (hz : 0 ≤ z)
    (hk : k ≤ m) :
    (∑ i ∈ range k, inc F m i * (if tick F m (i+1) ≤ z then 1 else 0)) ≤
      min z (tick F m k) := by
  induction k with
  | zero => simp [tick, h.zero, hz]
  | succ k ih =>
    have hk' := (Nat.le_succ k).trans hk
    have hb := ih hk'
    have ha := hb.trans (min_le_right _ _)
    rw [sum_range_succ]
    by_cases he : tick F m (k+1) ≤ z
    · rw [if_pos he, mul_one, min_eq_right he, inc]
      exact (add_le_add_left ha _).trans_eq (by ring)
    rw [if_neg he, mul_zero, add_zero]
    exact le_min (hb.trans (min_le_left _ _)) (ha.trans (tick_mono h hm (Nat.le_succ k) hk))

/-- A low-coordinate expansion bound acts on high-coordinate fiber sizes.
The output upper bounds z need only dominate the shifted input at every
allowed low pair. -/
theorem Shape.fibers (h : Shape F) {S : Finset α} (hs : S.Nonempty)
    (hm : 0 < m) {R : α → α → Prop} (hR : Expands F S R)
    (r : α → ℕ) (hr : ∀ x ∈ S, r x ≤ m)
    (z : α → ℝ) (hz : ∀ y ∈ S, 0 ≤ z y)
    (hrz : ∀ x ∈ S, ∀ y ∈ S, R x y → F ((r x : ℝ) / m) ≤ z y) :
    F ((∑ x ∈ S, (r x : ℝ) / m) / S.card) ≤ (∑ y ∈ S, z y) / S.card := by
  let gate (k : ℕ) (y : α) := if tick F m (k + 1) ≤ z y then (1 : ℝ) else 0
  calc
    _ ≤ _ := h.layer_bound hs hm r hr
    _ ≤ ∑ k ∈ range m, inc F m k * ((∑ y ∈ S, gate k y) / S.card) := by
      refine sum_le_sum ?_
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr
        (tick_mono h hm (Nat.le_succ k) (mem_range.mp hk)))
      simp only [gate, sum_boole]
      apply hR _ (filter_subset _ _) _ (filter_subset _ _)
      intro x hx y hy hxy
      obtain ⟨hx', hkx⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hy, (tick_mono h hm hkx (hr x hx')).trans (hrz x hx' y hy hxy)⟩
    _ = (∑ y ∈ S, ∑ k ∈ range m, inc F m k * gate k y) / S.card := by
      simp only [← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm]
    _ ≤ _ := div_le_div_of_nonneg_right (sum_le_sum fun y hy =>
      (output_sum h hm (hz y hy) le_rfl).trans (min_le_left _ _)) (by positivity)

end
end CollatzLocal.Narrow.Gauss
end
