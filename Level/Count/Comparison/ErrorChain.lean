module

public import Level.Count.Comparison.ErrorCross
public import Level.Count.Comparison.ActiveFamily

/-!
# Renewal inequality from the finite table

On the first head, release all restrictions whose stopping word is too
long. On each conductor interval, retain the selected counts and apply
the energy estimate. The barrier term only sees first crossings between
the previous and current binary head times.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five ActiveEnergy

variable {A D : Finset BWord} {V : ℕ → ℝ} {I : ℕ → ℕ}
variable {c m n N i q k : ℕ} {E b : ℝ}

def edge (I : ℕ → ℕ) (N n i : ℕ) := if i < N then (atom (I i)).m else n

def date (I : ℕ → ℕ) (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (atom (I (min i (N - 1)))).H

theorem date_succ (I : ℕ → ℕ) (hi : i < N) : date I N (i + 1) = (atom (I i)).H := by
  rw [date, min_eq_left (by omega : i ≤ N - 1)]

theorem Valid.start (hv : Valid c m n N I) : edge I N n 0 = m := by
  rw [edge, ite_eq_left hv.1, hv.2.1]

theorem Valid.strict (hv : Valid c m n N I) : m < n := by
  rw [← hv.2.1]
  obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hv.2.2 0 hv.1
  exact h

theorem Valid.conductor (hv : Valid c m n N I) (hi : i < N) :
    (atom (I i)).m < edge I N n (i + 1) ∧ edge I N n (i + 1) ≤ (atom (I i)).n := by
  obtain ⟨_, _, _, _, _, _, _, h, hn, he, _⟩ := hv.2.2 i hi
  rw [edge]
  split
  · rename_i h'
    rw [ite_eq_left h'] at he
    exact ⟨h.trans_eq he.1, he.1.ge⟩
  · rename_i h'
    rw [ite_eq_right h'] at he
    exact ⟨hn, he⟩

theorem Valid.edges (hv : Valid c m n N I) : Monotone (edge I N n) := by
  refine monotone_nat_of_le_succ fun i => ?_
  by_cases hi : i < N
  · rw [edge, ite_eq_left hi]
    exact (hv.conductor hi).1.le
  · simp [edge, hi, show ¬i + 1 < N by omega]

theorem Valid.dates (hv : Valid c m n N I) : Monotone (date I N) := by
  refine monotone_nat_of_le_succ fun i => ?_
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    by_cases hi : i + 1 < N
    · obtain ⟨_, _, _, _, _, _, _, _, _, he, _⟩ := hv.2.2 i (by omega)
      rw [ite_eq_left hi] at he
      rw [date_succ I (by omega : i < N), date_succ I hi]
      exact he.2
    rw [date, date, min_eq_right (by omega : N - 1 ≤ i),
      min_eq_right (by omega : N - 1 ≤ i + 1)]

theorem Valid.ceiling (hv : Valid c m n N I) : date I N N ≤ height c := by
  have he := hv.1
  have hi : N - 1 < N := by omega
  obtain ⟨_, _, _, hh, _⟩ := hv.2.2 _ hi
  have hd := date_succ I hi
  rw [Nat.sub_add_cancel he] at hd
  exact hd.trans_le hh

theorem subset_loss (hc : ∀ w ∈ A, ones w ≤ q) (hs : D ⊆ A) :
    residueAvg q (fun x => |refHead q A x - refHead q D x|) = bmass A - bmass D := by
  have he (x : ResidueGroup q) : 0 ≤ refHead q A x - refHead q D x :=
    sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => bT_nonneg (fun _ => refDensity_nonneg _ _) x))
  simp only [abs_of_nonneg (he _)]
  unfold refHead headLaw
  rw [residueAvg_sub, residueAvg_sum_bT_refDensity _ hc,
    residueAvg_sum_bT_refDensity _ (fun w hw => hc w (hs hw))]

noncomputable def keep (A : Finset BWord) (c : ℕ) (a : Atom) :=
  (live A (2 ^ c) a.H).filter fun w => ones w ∈ Icc a.l a.r

theorem keep_loss (A : Finset BWord) (c : ℕ) (a : Atom) (hq : a.H ≤ q) :
    residueAvg q (fun x => |refHead q (live A (2 ^ c) a.H) x - refHead q (keep A c a) x|) ≤
      bmass ((safeHeads (2 ^ c) a.H).filter (fun w => ones w ∉ Icc a.l a.r)) := by
  have hc (w : BWord) (hw : w ∈ live A (2 ^ c) a.H) : ones w ≤ q :=
    (ones_le_length w).trans ((mem_safeHeads.mp (live_subset _ _ _ hw)).1.trans_le hq)
  rw [keep, subset_loss hc (filter_subset _ _)]
  unfold bmass
  rw [← sum_filter_add_sum_filter_not (live A (2 ^ c) a.H) (fun w => ones w ∈ Icc a.l a.r),
    add_sub_cancel_left]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (live_subset _ _ _))
    (fun _ _ _ => by positivity)

private theorem verify_cut (check : Verify) (hc : Coeff c) (hv : Valid c m n N I)
    (hi : i < N) (hq : n ≤ q) (A : Finset BWord) :
    residueAvg q (fun x => detail (edge I N n i) (edge I N n (i + 1))
      (refHead q (keep A c (atom (I i)))) x ^ 2) ≤ ((atom (I i)).e / (2 : ℝ) ^ 60) ^ 2 ∧
    bmass ((safeHeads (2 ^ c) (atom (I i)).H).filter
      (fun w => ones w ∉ Icc (atom (I i)).l (atom (I i)).r)) ≤ charge c (atom (I i)) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, _, _, _, h₈⟩ := hv.2.2 i hi
  have hh := check.bands _ h₁
  simp only [h₂] at hh
  obtain ⟨hr, he⟩ := hh hc h₃ h₄ h₅ h₆ h₇ h₈
  obtain ⟨ht, hu⟩ := hv.conductor hi
  have hq' : edge I N n (i + 1) ≤ q := by
    exact (hv.edges hi).trans (by rw [edge, ite_eq_right (lt_irrefl _)]; exact hq)
  rw [edge, ite_eq_left hi]
  exact ⟨he q _ ht.le hu hq' _ (fun _ hw => live_subset _ _ _ (mem_filter.mp hw).1)
    (fun _ hw => (mem_filter.mp hw).2), hr⟩

private theorem chain (check : Verify) (hv : Ledger V) (hs : ∀ r < m, Holds r (V r))
    (hc : Coeff c) (ht : Valid c m n N I) (ha : Front A k) (hk : k ≤ 67 * m / 100)
    (hl : ∀ w ∈ A, w.length ≤ (atom (I 0)).H)
    (hq : n + 2500 ≤ q) (hh : height c ≤ q) :
    BandBound m n (refHead q A) (∑ i ∈ range N, ((atom (I i)).e / (2 : ℝ) ^ 60) ^ 2)
      (2 * ((∑ i ∈ range N, charge c (atom (I i))) + hitFee V c m n)) := by
  have hn : edge I N n N = n := by simp [edge]
  have hs' (i : ℕ) (hi : i ≤ N) : edge I N n i ≤ n := (ht.edges hi).trans_eq hn
  have hh' (i : ℕ) (hi : i ≤ N) : date I N i ≤ q :=
    (ht.dates hi).trans (ht.ceiling.trans hh)
  have h₀ (i : ℕ) (hi : i < N) : (atom (I i)).H ≤ q :=
    (date_succ I hi).symm.trans_le (hh' _ hi)
  let T (i : ℕ) := layer q A (2 ^ c) (date I N i)
  let P (i : ℕ) := refHead q (keep A c (atom (I i)))
  let cost (i : ℕ) := paid V m n c (date I N i)
  have he (i : ℕ) (hi : i < N) :=
    (verify_cut check hc ht hi (by omega : n ≤ q) A).1
  have hb (i : ℕ) (hi : i < N) : residueAvg q (fun x =>
      |detail (edge I N n i) (edge I N n N) (fun y => T i y - T (i + 1) y) x|) ≤
      2 * (cost (i + 1) - cost i) := by
    rw [hn]
    exact layer_change hv hs ha hk ht.strict
      (ht.start.symm.trans_le (ht.edges (Nat.zero_le _))) (hs' i hi.le) hq
      (ht.dates (Nat.le_succ i)) (hh' _ hi) c
  have hr (i : ℕ) (hi : i < N) : residueAvg q (fun y => |T (i + 1) y - P i y|) ≤
      charge c (atom (I i)) := by
    have ht' : (atom (I 0)).H ≤ (atom (I i)).H := by
      rw [← date_succ I ht.1, ← date_succ I hi]
      exact ht.dates (Nat.succ_le_succ (Nat.zero_le i))
    unfold T P
    rw [date_succ I hi, layer_eq ha (fun w hw => (hl w hw).trans ht') hc.barrier (h₀ i hi)]
    exact (keep_loss A c _ (h₀ i hi)).trans
      (verify_cut check hc ht hi (by omega : n ≤ q) A).2
  have hall := error_bands (edge I N n) T P
    (fun i => ((atom (I i)).e / (2 : ℝ) ^ 60) ^ 2)
    (fun i => cost (i + 1) - cost i) (fun i => charge c (atom (I i))) N ht.edges he hb hr
  have hbase : T 0 = refHead q A := layer_zero _ _ _
  have hcost : cost 0 = 0 := by simp [cost, date, paid, HeadRow.touch]
  rw [ht.start, hn, hbase, sum_add_distrib, sum_range_sub, hcost, sub_zero, add_comm] at hall
  exact hall.mono le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add_right (paid_cap check hv hc ht.ceiling m n) _) (by norm_num))

private theorem restore {f g : ResidueGroup q → ℝ} {a : ℝ}
    (hc : BandBound m n g E b) (ha : residueAvg q (fun x => |f x - g x|) ≤ a) :
    BandBound m n f E (2 * a + b) := by
  obtain ⟨t, ht, hz, he, hr⟩ := hc
  refine ⟨t, ht, hz, he, ?_⟩
  have hd (x : ResidueGroup q) : |detail m n f x - t x| ≤
      |detail m n (fun y => f y - g y) x| + |detail m n g x - t x| := by
    rw [detail_sub]
    exact abs_sub_le _ _ _
  exact (residueAvg_mono hd).trans ((residueAvg_add _ _).trans_le
    (add_le_add ((residueAvg_abs_detail_le _ _ _).trans
      (mul_le_mul_of_nonneg_left ha (by norm_num))) hr))

theorem priced_bound (check : Verify) (hv : Ledger V) (hs : ∀ r < m, Holds r (V r))
    (hc : Coeff c) (hp : Priced V c m n k E b) (ha : Front A k)
    (hk : k ≤ 67 * m / 100) (hq : n ≤ q) :
    BandBound m n (refHead q A) E (2 * b) := by
  obtain ⟨N, I, ht, he, hb⟩ := hp
  let D := q + 2500 + height c
  have hd : q ≤ D := by unfold D; omega
  have hkm : k ≤ m := by omega
  have hmn := ht.strict
  have h₁ := chain check hv hs hc ht (ha.trim (atom (I 0)).H) hk
    (trim_length _ _) (by unfold D; omega : n + 2500 ≤ D) (by unfold D; omega)
  have h₂ : residueAvg D (fun x => |refHead D A x -
      refHead D (trim A (atom (I 0)).H) x|) ≤ lateFee k (atom (I 0)).H := by
    have hsub : trim A (atom (I 0)).H ⊆ A := filter_subset _ _
    rw [subset_loss (fun _ hw => (ha.2 _ hw).1.trans (by omega : k ≤ D)) hsub]
    exact trim_loss ha _
  exact band_project hmn.le hq hd
    (refHead_proj hd (fun _ hw => (ha.2 _ hw).1.trans (by omega : k ≤ q)))
    ((restore h₁ h₂).mono he (by linarith only [hb]))

theorem Ledger.valid (hv : Ledger V) (check : Verify) (m : ℕ) : Holds m (V m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · intro q _ A ha
      exact (variation_one _ _ ha (by omega)).trans hv.2.1
    rcases hv.2.2 m hm with h | ⟨E, b, hp, hb⟩
    · have hh := (ih (m - 1) (by omega)).succ
      rw [Nat.sub_add_cancel hm] at hh
      exact fun q hq A ha => (hh q hq A ha).trans h
    intro q hq A ha
    have he := band_abs (priced_bound check hv ih (Or.inl rfl) hp ha le_rfl
      (by omega : m + 320 ≤ q))
    rw [projectionVariation]
    linarith only [he, hb]

open Active in
private def markScan : ℕ → Bool
  | 0 => true
  | j + 1 => decide (d (j + look j) - d j ≤ 67 * curQ j / 100) && markScan j

open Active in
private theorem markCount {j : ℕ} (hj : j < 67) : d (j + look j) - d j ≤ 67 * curQ j / 100 := by
  suffices aux : ∀ N, markScan N = true → j < N → d (j + look j) - d j ≤ 67 * curQ j / 100 from
    aux 67 (by decide +kernel) hj
  intro N
  induction N with
  | zero => omega
  | succ n ih =>
    intro hs hn
    rw [markScan, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with rfl | h
    · exact hs.1
    exact ih hs.2 h

open Active in
theorem priced_law_of_verify (check : Verify) (hv : Ledger V) {j : ℕ}
    (hc : c = 4 ∨ c = 12) (hj : j < 67)
    (hp : Priced V c (curQ j) (nextQ j) (d (j + look j) - d j) E b) (S : ℕ) :
    BandBound (curQ j) (nextQ j) (law j (look j) (nextQ j) S) E (2 * b) := by
  have h₀ : j + look j ≤ 259 := by have := look_le j; omega
  have ha : Front (tails j (look j) S) (d (j + look j) - d j) := by
    refine ⟨tails_prefix h₀ _, ?_⟩
    intro w hw
    refine ⟨(tails_count h₀ hw).le, ?_⟩
    cases hn : look j with
    | zero => rw [hn, tails, mem_singleton] at hw; exact Or.inl hw
    | succ i => rw [hn] at hw; exact Or.inr (tails_last hw).1
  exact priced_bound check hv (fun r _ => hv.valid check r) (Or.inr hc) hp ha (markCount hj) le_rfl

end CollatzLocal.Narrow.Renew
end
