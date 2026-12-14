module

public import Level.Count.Comparison.ErrorCertificate
public import Level.Count.Comparison.ErrorEvents

/-!
# Charging the law at a first crossing

A prefix with d ones sees the comparison at conductors reduced by d.
The residual number of ones is at most 67 percent of the reduced
starting conductor. Thus only strictly earlier nodes of the renewal
table are needed. The variations telescope over all head times.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Renew
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five ActiveEnergy HeadRow

variable {A : Finset BWord} {V : ℕ → ℝ} {m n s q c k d H L : ℕ}

def Coeff (c : ℕ) := c = 2 ∨ c = 4 ∨ c = 12

theorem Coeff.pos (hc : Coeff c) : 0 < c := by unfold Coeff at hc; omega

theorem Coeff.barrier (hc : Coeff c) : (1 : ℝ) < 2 ^ c :=
  one_lt_pow₀ (by norm_num) hc.pos.ne'

theorem height_bound (c : ℕ) : height c ≤ 10000 := by unfold height; split_ifs <;> decide

/-- Conditions certified by the packed count and energy checks. -/
structure Verify : Prop where
  hits : ∀ c, Coeff c → ∀ d ≤ height c,
    hitP (2 ^ c) (height c) d ≤ (Batch.digit (hit c) d : ℝ) / 2 ^ 48
  bands : ∀ i < 400,
    let a := atom i
    Coeff a.c → 0 < a.H → a.H ≤ height a.c → a.l ≤ a.r → a.r ≤ a.H → a.r < a.m →
    (a.c = 12 → a.l = winLo a.H (radius a) ∧ a.r = winHi a.H (radius a) ∧
      16 * a.H ≤ radius a ^ 2) →
    bmass ((safeHeads (2 ^ a.c) a.H).filter (fun w => ones w ∉ Icc a.l a.r)) ≤ charge a.c a ∧
    ∀ q s, a.m ≤ s → s ≤ a.n → s ≤ q → ∀ T : Finset BWord,
      T ⊆ safeHeads (2 ^ a.c) a.H → (∀ w ∈ T, ones w ∈ Icc a.l a.r) →
      residueAvg q (fun x => detail a.m s (refHead q T) x ^ 2) ≤
        (a.e / (2 : ℝ) ^ 60) ^ 2

theorem after_nonneg (hv : Ledger V) (m n d : ℕ) : 0 ≤ after V m n d := by
  unfold after
  split
  · exact zero_le_one
  · exact le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hv.1 _))

theorem after_initial (hv : Ledger V) (hmn : m < n) (hd : d = 0 ∨ m < d) :
    after V m n d = 1 := by
  unfold after
  split
  · rfl
  · rename_i h
    rw [Nat.sub_eq_zero_of_le (hd.resolve_left h).le]
    have ht : (1 : ℝ) ≤ ((n - m + 319) / 320 : ℕ) := by
      exact_mod_cast (by omega : 1 ≤ (n - m + 319) / 320)
    exact min_eq_left (one_le_mul_of_one_le_of_one_le ht hv.2.1)

private theorem part_mass {u : BWord} (ha : Front A k) (hu : ones u ≤ q) (hk : k ≤ q)
    (s n : ℕ) : projectionVariation s n (part q A u) ≤ ((2 : ℝ) ^ u.length)⁻¹ := by
  have hh := ha.future u
  have hq (v : BWord) (hv : v ∈ future A u) : ones v ≤ q - ones u :=
    (hh.2 v hv).1.trans (Nat.sub_le_sub_right hk _)
  refine (variation_le_mass s n (f := part q A u) (bT_nonneg (refHead_nonneg _ _))).trans ?_
  rw [part, residueAvg_bT (by omega)]
  have ht : residueAvg (q - ones u) (refHead (q - ones u) (future A u)) ≤ 1 :=
    (residueAvg_sum_bT_refDensity _ hq).trans_le (bmass_le_one hh.1)
  exact mul_le_of_le_one_right (by positivity) ht

theorem part_bound {u : BWord} (hv : Ledger V) (hs : ∀ r < m, Holds r (V r))
    (ha : Front A k) (hk : k ≤ 67 * m / 100) (hmn : m < n) (hm : m ≤ s)
    (hn : s ≤ n) (hq : n + 2500 ≤ q) (hu : ones u ≤ q) :
    projectionVariation s n (part q A u) ≤ ((2 : ℝ) ^ u.length)⁻¹ * after V m n (ones u) := by
  by_cases h : ones u = 0 ∨ m < ones u
  · rw [after_initial hv hmn h, mul_one]
    exact part_mass ha hu (by omega) s n
  push Not at h
  have hx : ones u ≤ s := by omega
  rw [part, variation_prefix hx hn (by omega), after, ite_eq_right h.1]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
  · exact variation_one _ _ (ha.future u) (by omega)
  have ht := (hs (m - ones u) (by omega)).later
    (Nat.sub_le_sub_right hm (ones u))
  exact ht.span (hv.1 _) (Nat.sub_le_sub_right hn _) (by omega)
    ((ha.future u).mono (by omega)) _ (by omega)

theorem touch_mono (B : ℝ) (h : L ≤ H) : touch B L ⊆ touch B H := by
  intro w hw
  obtain ⟨i, hi, hs⟩ := mem_touch.mp hw
  exact mem_touch.mpr ⟨i, hi.trans_le h, hs⟩

noncomputable def paid (V : ℕ → ℝ) (m n c H : ℕ) : ℝ :=
  ∑ w ∈ touch (2 ^ c) H, ((2 : ℝ) ^ w.length)⁻¹ * after V m n (ones w)

theorem paid_cap (check : Verify) (hv : Ledger V) (hc : Coeff c)
    (hh : H ≤ height c) (m n : ℕ) : paid V m n c H ≤ hitFee V c m n := by
  have hi (w : BWord) (hw : w ∈ touch ((2 : ℝ) ^ c) (height c)) :
      ones w ∈ range (height c + 1) := by
    obtain ⟨j, hj, ht, _⟩ := mem_touch.mp hw
    exact mem_range.mpr (Nat.lt_succ_of_le ((ones_le_length w).trans (by omega)))
  have h₀ : paid V m n c H ≤ paid V m n c (height c) :=
    sum_le_sum_of_subset_of_nonneg (touch_mono _ hh)
      (fun _ _ _ => mul_nonneg (by positivity) (after_nonneg hv _ _ _))
  refine h₀.trans ?_
  rw [paid, ← sum_fiberwise_of_maps_to (g := ones) hi, hitFee]
  refine sum_le_sum fun i h => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (check.hits c hc i
    (Nat.le_of_lt_succ (mem_range.mp h))) (after_nonneg hv _ _ _))
  rw [hitP, bmass, sum_mul]
  exact sum_le_sum fun _ hw => le_of_eq (by rw [(mem_filter.mp hw).2])

theorem layer_change (hv : Ledger V) (hs : ∀ r < m, Holds r (V r))
    (ha : Front A k) (hk : k ≤ 67 * m / 100) (hmn : m < n) (hm : m ≤ s)
    (hn : s ≤ n) (hq : n + 2500 ≤ q) (hl : L ≤ H) (hh : H ≤ q) (c : ℕ) :
    residueAvg q (fun x => |detail s n
      (fun y => layer q A (2 ^ c) L y - layer q A (2 ^ c) H y) x|) ≤
      2 * (paid V m n c H - paid V m n c L) := by
  have ht := touch_mono ((2 : ℝ) ^ c) hl
  let U := touch ((2 : ℝ) ^ c) H \ touch (2 ^ c) L
  have he (y : ResidueGroup q) : layer q A (2 ^ c) L y - layer q A (2 ^ c) H y =
      ∑ w ∈ U, part q A w y := by
    unfold U layer
    rw [sum_sdiff_eq_sub ht]
    ring
  simp only [he]
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine (variation_sum s n U (part q A)).trans ?_
  rw [paid, paid, ← sum_sdiff_eq_sub ht]
  refine sum_le_sum fun w hw => part_bound hv hs ha hk hmn hm hn hq ?_
  obtain ⟨j, hj, h₀, _⟩ := mem_touch.mp (mem_sdiff.mp hw).1
  exact (ones_le_length w).trans (by omega)

end CollatzLocal.Narrow.Renew
end
