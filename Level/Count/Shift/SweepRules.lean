module

public import Level.Five.SmoothWindow
public import Level.Five.ScaleBasic
public import Level.Five.IntervalProduct
public import Level.Five.IntervalAdd
public import Level.Count.Forecast.BudgetCompare
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Entropy comparison through a shared interval

A common part of mass at least 1 − 2⁻⁴⁰ is enough to align the entropy
of two interval perturbations, even if the displacement depends on the sample.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute FourRoute.Smooth

variable {α : Type*} [Fintype α]

private theorem neg_part {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    -a * log b ≤ negMulLog a := by
  rcases ha.eq_or_lt with e | h
  · simp [← e]
  rw [negMulLog_def]
  exact mul_le_mul_of_nonpos_left (log_le_log h hab) (neg_nonpos.mpr ha)

private theorem ent_subadd {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    ent (fun x => p x + q x) ≤ ent p + ent q := by
  unfold ent
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [negMulLog_def]
  rw [neg_add, add_mul]
  exact add_le_add (neg_part (hp x) (le_add_of_nonneg_right (hq x)))
    (neg_part (hq x) (le_add_of_nonneg_left (hp x)))

private theorem lower_part {p q : α → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (hd : ∀ x, t * p x ≤ q x) : t * ent p ≤ ent q := by
  let r := fun x => q x - t * p x
  have hr : ∀ x, 0 ≤ r x := fun x => sub_nonneg.mpr (hd x)
  have hrow (b : Bool) (x : α) : 0 ≤ (if b then (fun i => t * p i) else r) x := by
    cases b
    · exact hr x
    · exact mul_nonneg ht (hp x)
  have hm := sum_massEnt_le (p := fun b : Bool => if b then (fun i => t * p i) else r) hrow
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] at hm
  have hre : (fun x => t * p x + r x) = q := by
    funext x
    unfold r
    ring
  have hep : massEnt p = ent p := by rw [massEnt, hs, negMulLog_one, sub_zero]
  have heq : massEnt q = ent q := by rw [massEnt, hq, negMulLog_one, sub_zero]
  rw [massEnt_scale, hre, hep, heq] at hm
  exact (le_add_of_nonneg_right (massEnt_nonneg hr)).trans hm

private theorem small_complement :
    negMulLog (1 - 1 / 2 ^ 40) + negMulLog (1 / 2 ^ 40) +
      1 / 2 ^ 40 * 19020 ≤ log 2 / 10000000 := by
  let z : ℝ := 1 - 1 / 2 ^ 40
  have hz : 0 < z := by unfold z; norm_num
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hz)) hz.le
  rw [log_inv, mul_sub, mul_inv_cancel₀ hz.ne', mul_one] at h
  unfold z at h
  simp only [negMulLog_def]
  rw [log_div one_ne_zero (by positivity), log_one, log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [h, log_two_gt_d9, log_two_lt_d9]

theorem common_ent [Nonempty α] {p q c : α → ℝ}
    (hc : ∀ x, 0 ≤ c x) (hs : ∑ x, c x = 1)
    (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (hu : ∀ x, (1 - 1 / 2 ^ 40) * c x ≤ p x)
    (hv : ∀ x, (1 - 1 / 2 ^ 40) * c x ≤ q x)
    (hsize : log (Fintype.card α) ≤ 19020) :
    ent p ≤ ent q + log 2 / 10000000 := by
  let e : ℝ := 1 / 2 ^ 40
  let t := 1 - e
  let r := fun x => (p x - t * c x) / e
  have he : 0 < e := by unfold e; positivity
  have ht : 0 ≤ t := by unfold t e; norm_num
  have hr : ∀ x, 0 ≤ r x := fun x => div_nonneg (sub_nonneg.mpr (hu x)) he.le
  have hsum : ∑ x, r x = 1 := by
    unfold r
    rw [← sum_div, sum_sub_distrib, ← mul_sum, hp, hs, mul_one, show 1 - t = e by unfold t; ring,
      div_self he.ne']
  have h := ent_subadd (p := fun x => t * c x) (q := fun x => e * r x)
    (fun x => mul_nonneg ht (hc x)) (fun x => mul_nonneg he.le (hr x))
  have heq : (fun x => t * c x + e * r x) = p := by
    funext x
    unfold r
    rw [mul_div_cancel₀ _ he.ne', add_sub_cancel]
  rw [heq, ent_scale, ent_scale, hsum, hs] at h
  have h₁ : t * ent c ≤ ent q := lower_part ht hc hs hq hv
  have h₂ := mul_le_mul_of_nonneg_left ((ent_le_log_card r hr hsum).trans hsize) he.le
  have h₃ : negMulLog t + negMulLog e + e * 19020 ≤ log 2 / 10000000 := small_complement
  refine h.trans ?_
  calc
    _ = t * ent c + (negMulLog t + negMulLog e + e * ent r) := by ring
    _ ≤ ent q + (negMulLog t + negMulLog e + e * 19020) :=
      add_le_add h₁ (add_le_add le_rfl h₂)
    _ ≤ _ := add_le_add le_rfl h₃

end CollatzLocal.Narrow.Sweep
end

/-!
# Clipping a common portion from two noisy labels

Only the displacement on the support matters. Neither the displacement
nor its sign needs to be independent of the two labels.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute FourRoute.Smooth

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

omit [Fintype β] in
theorem push_twice (w : Ω → ℝ) (X : Ω → α) (f : α → β) :
    push w (fun z => f (X z)) = push (push w X) f := by
  classical
  funext x
  simpa only [push, mul_ite, mul_one, mul_zero] using
    (push_test w X (fun y => if f y = x then 1 else 0)).symm

omit [Fintype β] in
theorem push_equiv (w : α → ℝ) (e : α ≃ β) : push w e = w ∘ e.symm := by
  classical
  funext y
  simp [push, ← Equiv.eq_symm_apply]

theorem push_scaled {n : ℕ} {w : Ω → ℝ} {X : Ω → ZMod (Route.P n)}
    {p : ZMod (Route.P n) → ℝ} (hp : push w X = p) (D : ℕ) :
    push w (fun z => 2 ^ D * X z) = FourRoute.Sweep.scaled n D p := by
  change push w (fun z => FourRoute.Sweep.scaleEquiv n D (X z)) = _
  rw [push_twice, hp, push_equiv]
  rfl

variable [AddCommGroup α]

private theorem common_clip {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) (B : α)
    {M S : ℕ} (hS : 0 < S) (hSM : S ≤ M) (hlarge : 2 ^ 40 * (M - S) ≤ M)
    (u v : Ω → α) (hmove : ∀ z, 0 < w z → ∃ k : ℕ, k + S ≤ M ∧ u z + k • B = v z) :
    ∀ x, (1 - 1 / 2 ^ 40) * convolve (push w v) (interval B S) x ≤
      convolve (push w u) (interval B M) x := by
  have hM : (0 : ℝ) < M := by exact_mod_cast (hS.trans_le hSM)
  have ht : 1 - 1 / 2 ^ 40 ≤ (S : ℝ) / M := by
    have h : (2 : ℝ) ^ 40 * ((M : ℝ) - S) ≤ M := by
      have z : (2 : ℝ) ^ 40 * ((M - S : ℕ) : ℝ) ≤ M := by exact_mod_cast hlarge
      rwa [Nat.cast_sub hSM] at z
    rw [le_div_iff₀ hM]
    linarith only [h]
  intro x
  refine (mul_le_mul_of_nonneg_right ht
    (convolve_nonneg (push_nonneg hw v) (interval_nonneg B S) x)).trans ?_
  rw [convolve_push, convolve_push, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rcases (hw z).eq_or_lt with hz | hz
  · simp [← hz]
  obtain ⟨k, hk, he⟩ := hmove z hz
  rw [mul_left_comm, ← he, ← sub_sub]
  exact mul_le_mul_of_nonneg_left (interval_clip B hS hk _) hz.le

/-- Starting from labels differing by at most K, one interval may additionally
lose K positions to an integer quotient. -/
theorem shared_interval {w : Ω → ℝ} (hw : ∀ z, 0 ≤ w z) (hs : ∑ z, w z = 1)
    (u v : Ω → α) (B : α) {M N K : ℕ} (hk : 0 < K)
    (hbig : 2 ^ 42 * K ≤ M) (hN : N ≤ M) (hround : M ≤ N + K)
    (hm : ∀ z, 0 < w z → ∃ k : ℕ, k ≤ 2 * K ∧ v z + k • B = u z + K • B) :
    ∃ c : α → ℝ, (∀ x, 0 ≤ c x) ∧ (∑ x, c x = 1) ∧
      (∀ x, (1 - 1 / 2 ^ 40) * c x ≤ convolve (push w u) (interval B M) x) ∧
      ∀ x, (1 - 1 / 2 ^ 40) * c x ≤ convolve (push w v) (interval B N) x := by
  let S := N - 2 * K
  let f := fun z => u z + K • B
  have hS : 0 < S := by unfold S; omega
  refine ⟨convolve (push w f) (interval B S),
    convolve_nonneg (push_nonneg hw f) (interval_nonneg B S), ?_, ?_, ?_⟩
  · rw [sum_convolve, sum_interval B hS, sum_push, hs, one_mul]
  · refine common_clip hw B hS (by unfold S; omega) (by unfold S; omega) u f ?_
    exact fun _ _ => ⟨K, by unfold S; omega, rfl⟩
  · refine common_clip hw B hS (by unfold S; omega) (by unfold S; omega) v f ?_
    intro z hz
    obtain ⟨k, h, he⟩ := hm z hz
    exact ⟨k, by unfold S; omega, he⟩

end CollatzLocal.Narrow.Sweep
end

/-!
# Combining the gains from the low slices

All the conditional laws use the same two noise intervals. Convexity
under mixing controls the extra gain after their labels are forgotten.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset Real FourRoute

variable {ι α : Type*} [Fintype ι] [Fintype α] [AddCommGroup α]

theorem average_gain {w : ι → ℝ} {A U V : ι → α → ℝ} {v z : α → ℝ}
    {c r : ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hu : ∀ i x, 0 ≤ U i x) (hv : ∀ i x, 0 ≤ V i x)
    (hp : ∀ x, 0 ≤ v x) (hz : ∀ x, 0 ≤ z x) (hsz : ∑ x, z x = 1)
    (hc : 0 ≤ c) (hg : ∀ i,
      c * (ent (convolve (convolve (U i) v) z) - ent (convolve (U i) v)) ≤
        ent (V i) - ent (A i) + r) :
    c * (ent (convolve (convolve (mix w U) v) z) - ent (convolve (mix w U) v)) ≤
      ent (mix w V) - (∑ i, w i * ent (A i)) + r := by
  let W i := convolve (U i) v
  have he : convolve (mix w U) v = mix w W := by
    unfold W
    simp_rw [← channelOutput_noise]
    exact channelOutput_mix _ _ _
  have hm := convolve_gain_mix (r := W) hz hsz hw (fun i => convolve_nonneg (hu i) hp)
  rw [he]
  calc
    _ ≤ c * ∑ i, w i * (ent (convolve (W i) z) - ent (W i)) :=
      mul_le_mul_of_nonneg_left hm hc
    _ = ∑ i, w i * (c * (ent (convolve (W i) z) - ent (W i))) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ ∑ i, w i * (ent (V i) - ent (A i) + r) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (hw i)
    _ ≤ _ := by
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hs, one_mul]
      linarith only [ent_mix_ge hw hs hv]

/-- Convert the entropy comparison to the common scaled units. -/
theorem scaled_gain {p q A B H J Z s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hp : p ≤ J + Z) (hg : t / (s + t) * (B - A) ≤ q - Z + log 2 / 16000) :
    t * (-(65536 * (H - B) / log 2) - -(65536 * (H - A) / log 2)) ≤
      (s + t) * (65536 * (J + H - p) / log 2 - 65536 * (H - q) / log 2 + 65536 / 16000) := by
  have hst : 0 < s+t := add_pos_of_pos_of_nonneg hs ht
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have h : t * (B - A) ≤ (J - p + q + log 2 / 16000) * (s + t) := by
    rw [← div_le_iff₀ hst, ← div_mul_eq_mul_div]
    exact hg.trans (by linarith only [hp])
  calc
    _ = 65536 * (t * (B - A)) / log 2 := by ring
    _ ≤ 65536 * ((J - p + q + log 2 / 16000) * (s + t)) / log 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hlog.le
    _ = _ := by field_simp; ring

/-- A depth of at most one hundred absorbs the error of both endpoint probes. -/
theorem charge_aligned {i : ℕ} {s t u v A B X Y : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hi : i ≤ 100)
    (hA : |A - X| ≤ i * (65536 / 10000000 : ℝ))
    (hB : |B - Y| ≤ i * (65536 / 10000000 : ℝ))
    (h : t * (B - A) ≤ (s + t) * (u - v + 65536 / 16000)) :
    t * (Y - X) ≤ (s + t) * (u - v + 65536 / 10000) := by
  have hi' : (i : ℝ) ≤ 100 := by exact_mod_cast hi
  have he : Y - X ≤ B - A + 2 := by
    linarith only [(abs_le.mp hA).2, (abs_le.mp hB).1, hi']
  calc
    _ ≤ t * (B - A + 2) := mul_le_mul_of_nonneg_left he ht
    _ ≤ (s + t) * (u - v + 65536 / 16000) + (s + t) * 2 := by
      rw [mul_add]
      exact add_le_add h (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hs) (by norm_num))
    _ ≤ _ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hs ht)

end CollatzLocal.Narrow.Sweep
end

/-!
# The contribution of each active block to one phase

A phase pays for disjoint windows of the initial entropy curve. At the
edges we may drop unused increments because every increment is nonnegative.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset

noncomputable def piece (E : ℕ → ℝ) (T d : ℕ) : ℝ :=
  ∑ a ∈ Ico (T + 91) (T + d), E a

noncomputable def edge (E : ℕ → ℝ) (m D j : ℕ) : ℝ :=
  if j < 91 then piece E (j + m * D) (D - 1 - j) else piece E 0 j

noncomputable def middle (E : ℕ → ℝ) (m D j : ℕ) : ℝ :=
  ∑ i ∈ range m, piece E (j + i * D) D

theorem middle_succ (E : ℕ → ℝ) (m D j : ℕ) :
    middle E (m + 1) D j = middle E m D j + piece E (j + m * D) D :=
  sum_range_succ _ _

theorem telescope (F : ℕ → ℝ) {x y : ℕ} (h : x ≤ y) :
    (∑ i ∈ Ico x y, (F (i + 1) - F i)) = F y - F x := by
  have hr (m : ℕ) : (∑ i ∈ range m, (F (i + 1) - F i)) = F m - F 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring
  have he := sum_range_add_sum_Ico (fun i => F (i + 1) - F i) h
  rw [hr, hr] at he
  linarith only [he]

theorem piece_eq (F : ℕ → ℝ) (T : ℕ) {d : ℕ} (h : 91 ≤ d) :
    piece (fun i => F (i + 1) - F i) T d = F (T + d) - F (T + 91) :=
  telescope F (by omega)

private theorem window_le (E : ℕ → ℝ) (he : ∀ a, 0 ≤ E a) (A B : Finset ℕ) :
    (∑ a ∈ A, if a ∈ B then E a else 0) ≤ ∑ a ∈ B, E a := by
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => he _)

/-- No independence between the chosen phases is required. -/
theorem phase_le {E : ℕ → ℝ} (he : ∀ a, 0 ≤ E a) {D j : ℕ}
    (m : ℕ) (hD : 183 ≤ D) (hj : j < D) :
    (∑ a ∈ Ico 91 (m * D + 182), if j ∈ activePhases m D a then E a else 0) ≤
      edge E m D j + middle E m D j := by
  classical
  let U := Ico 91 (m * D + 182)
  let W := fun i => Ico (j + i * D + 91) (j + i * D + D)
  let B := if j < 91 then Ico (j + m * D + 91) ((m + 1) * D - 1) else Ico 91 j
  have hB : (∑ a ∈ B, E a) = edge E m D j := by
    unfold B edge piece
    split
    · rw [Nat.add_mul, Nat.one_mul,
        show j + m * D + (D - 1 - j) = m * D + D - 1 by omega]
    · simp
  have hm (a : ℕ) : (if j ∈ activePhases m D a then E a else 0) ≤
      (if a ∈ B then E a else 0) + ∑ i ∈ range m, if a ∈ W i then E a else 0 := by
    have hpos (i : ℕ) (_ : i ∈ range m) : 0 ≤ if a ∈ W i then E a else 0 := by
      split <;> first | exact he a | exact le_rfl
    have hleft : 0 ≤ if a ∈ B then E a else 0 := by
      split <;> first | exact he a | exact le_rfl
    have hsingle (ha : a ∈ B) : E a ≤ (if a ∈ B then E a else 0) +
        ∑ i ∈ range m, if a ∈ W i then E a else 0 := by
      rw [ite_eq_left ha]
      exact le_add_of_nonneg_right (sum_nonneg hpos)
    split
    · rename_i h
      have hh : Active m D j a := (mem_filter.mp h).2
      rcases hh with ha | ⟨i, hi, hl, hu⟩ | ⟨hc, hl, hu⟩
      · apply hsingle
        unfold B
        rw [ite_eq_right (show ¬j < 91 by omega)]
        exact mem_Ico.mpr ha
      · have hmem : a ∈ W i := by
          rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc] at hu
          exact mem_Ico.mpr ⟨hl, hu⟩
        have hi' := single_le_sum hpos (mem_range.mpr hi)
        rw [ite_eq_left hmem] at hi'
        exact hi'.trans (le_add_of_nonneg_left hleft)
      · apply hsingle
        unfold B
        rw [ite_eq_left hc]
        exact mem_Ico.mpr ⟨hl, hu⟩
    · exact add_nonneg hleft (sum_nonneg hpos)
  have h := sum_le_sum (s := U) fun a _ => hm a
  rw [sum_add_distrib, sum_comm (s := U) (t := range m)] at h
  refine h.trans (add_le_add ((window_le E he U B).trans_eq hB) ?_)
  exact sum_le_sum fun i _ => window_le E he U (W i)

end CollatzLocal.Narrow.Sweep
end

/-!
# Running the blocks of a phase

A state records the remaining trits and time, the number of active
blocks already taken, the current position in a common curve and the
current entropy deficit. All price estimates are in 1/65536 bit units.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset

abbrev Stage := ℕ → ℕ → ℕ → ℕ → ℝ → Prop

def ActiveRule (S : Stage) (E : ℕ → ℝ) (D s t : ℕ) : Prop :=
  ∀ {n e i k d : ℕ} {u : ℝ}, 2400 ≤ n → n + 13 ≤ 12000 → i < 100 →
    91 ≤ d → d ≤ D → d ≤ e → S (n + 13) e i k u →
    ∃ v, S n (e - d) (i + 1) (k + d) v ∧
      (t : ℝ) * piece E k d ≤ (s + (t : ℝ)) * (u - v + 65536 / 10000)

variable {S : Stage} {E : ℕ → ℝ} {D s t n e j i m C x : ℕ} {q a : ℝ}

theorem full_run (hr : ActiveRule S E D s t) (hD : 183 ≤ D)
    (hn : 2400 ≤ n) (hmax : n + 13 * m ≤ 12000) (he : m * D ≤ e)
    (hm : i + m ≤ 100) (h : S (n + 13 * m) e i j q) :
    ∃ v, S n (e - m * D) (i + m) (j + m * D) v ∧
      (t : ℝ) * middle E m D j ≤
        (s + (t : ℝ)) * (q - v + m * (65536 / 10000 : ℝ)) := by
  induction m generalizing n with
  | zero =>
    refine ⟨q, by simpa using h, ?_⟩
    simp [middle]
  | succ m ih =>
    rw [Nat.succ_mul] at he
    simp only [Nat.succ_mul m D]
    rw [show n + 13 * (m + 1) = n + 13 + 13 * m by omega] at h
    obtain ⟨v,hv,hg⟩ := ih (n := n + 13) (by omega) (by omega) (by omega) (by omega) h
    obtain ⟨w, hw, hh⟩ := hr hn (by omega) (by omega) (by omega) le_rfl (by omega) hv
    refine ⟨w, ?_, ?_⟩
    · rw [show e - (m * D + D) = e - m * D - D by omega,
        show i + m.succ = i + m + 1 by omega, ← Nat.add_assoc j]
      exact hw
    · rw [middle_succ, Nat.cast_succ]
      linarith only [hh, hg]

private theorem run_phase (hr : ActiveRule S E D s t) (hD : 183 ≤ D)
    (hn : 2400 ≤ n) (hmax : n + 13 * (m + 1) ≤ 12000)
    (he : C + 63 + D * (m + 1) ≤ e) (hm : m < 100)
    (hstart : ∀ l < 91, S (n + 13 * (m + 1)) (e - (64 + l)) 0 l q)
    (hend : ∀ {c i k : ℕ} {v : ℝ}, C ≤ c → S n c i k v → (x : ℝ) ≤ v)
    (hj : j < D) :
    ∃ v : ℝ, (x : ℝ) ≤ v ∧
      (t : ℝ) * (edge E m D j + middle E m D j) ≤
        (s + (t : ℝ)) * (q - v + (m + (1 : ℝ)) * (65536 / 10000)) := by
  rw [Nat.mul_succ, Nat.mul_comm D m] at he
  by_cases h : j < 91
  · have hz := hstart j h
    rw [show n + 13 * (m + 1) = n + 13 + 13 * m by omega] at hz
    obtain ⟨v, hv, hg⟩ := full_run hr hD (n := n + 13) (m := m)
      (by omega) (by omega) (by omega) (by omega) hz
    obtain ⟨hlo, hhi⟩ := suffix_width hD h
    obtain ⟨w, hw, hh⟩ := hr hn (by omega) (by omega) hlo hhi (by omega) hv
    refine ⟨w, hend (by omega) hw, ?_⟩
    rw [edge, ite_eq_left h]
    linarith only [hg, hh]
  · have hz := hstart 0 (by decide)
    rw [show n + 13 * (m + 1) = n + 13 * m + 13 by omega] at hz
    obtain ⟨v, hv, hg⟩ := hr (n := n + 13 * m) (by omega) (by omega) (by omega)
      (by omega) hj.le (by omega) hz
    simp only [Nat.zero_add] at hv
    obtain ⟨w, hw, hh⟩ := full_run hr hD (n := n) (m := m) hn (by omega)
      (by omega) (by omega) hv
    refine ⟨w, hend (by omega) hw, ?_⟩
    rw [edge, ite_eq_right h]
    linarith only [hg, hh]

theorem phases_of_rule (hr : ActiveRule S E D s t) (hD : 183 ≤ D)
    (hn : 2400 ≤ n) (hmax : n + 13 * (m + 1) ≤ 12000)
    (he : C + 63 + D * (m + 1) ≤ e) (hm : m < 100)
    (hstart : ∀ l < 91, S (n + 13 * (m + 1)) (e - (64 + l)) 0 l q)
    (hend : ∀ {c i k : ℕ} {v : ℝ}, C ≤ c → S n c i k v → (x : ℝ) ≤ v)
    (hE : ∀ a, 0 ≤ E a)
    (htotal : q - a - 65536 / 100 ≤ ∑ z ∈ Ico 91 (m * D + 182), E z) :
    PhaseIncrements x m D s t q a := by
  refine ⟨E, fun z _ => hE z, htotal, ?_⟩
  intro j hj
  have hj' := mem_range.mp hj
  obtain ⟨v, hv, hh⟩ := run_phase hr hD hn hmax he hm hstart hend hj'
  refine (mul_le_mul_of_nonneg_left (phase_le hE m hD hj') (Nat.cast_nonneg t)).trans
    (hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have h100 : (m : ℝ) + 1 ≤ 100 := by exact_mod_cast (show m + 1 ≤ 100 by omega)
  linarith only [hv, h100]

end CollatzLocal.Narrow.Sweep
end

/-!
# One trajectory for all preliminary choices

At each earlier state take the long branch only once. Its deficit
reduction pays for the alternative short branch at this state, regardless
of which active width is tested later. Over-budget branches need no law.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Sweep

open Finset

/-- Precision, remaining time, deficit, and cost of the initial 155 bits. -/
abbrev Access := ℕ → ℕ → ℝ → ℝ → Prop

def Branch (A : Access) : Prop :=
  ∀ {n e : ℕ} {q a : ℝ}, 2400 ≤ n → 278 ≤ e → A (n + 13) e q a →
    ∃ u f v g, A n (e - 278) u f ∧ A n (e - 123) v g ∧
      v ≤ q ∧ 143 * g ≤ 1790 * (q - u)

def Finish (A : Access) (R C x : ℕ) : Prop :=
  ∀ {m e D s t : ℕ} {q a : ℝ},
    2400 + R + 13 * (m + 1) ≤ 12000 →
    183 ≤ D → 0 < s → m < 100 →
    317 * (2400 + R + 13 * (m + 1) - 1) ≤ 200 * (m * D + 238) →
    C + 63 + D * (m + 1) ≤ e → CubeGain (D - 91) 8 s t →
    A (2400 + R + 13 * (m + 1)) e q a → PhaseIncrements x m D s t q a

variable {A : Access} {n R C b p T x k i : ℕ} {δ : ℝ}

private def Answer (n b p T x : ℕ) (δ : ℝ) (h : ℕ → ℝ) (i : ℕ) : Prop :=
  ∀ D s t, OptionOK n b p T i D s t → CubeGain (D - 91) 8 s t →
    ∃ q a : ℝ, q ≤ δ - h i ∧
      (i = p → a ≤ 155 * 65536) ∧
      (i < p → 143 * a ≤ 1790 * (h (i + 1) - h i)) ∧
      PhaseIncrements x (fullBlocks b p i) D s t q a

private theorem Answer.agree {h g : ℕ → ℝ} (ha : Answer n b p T x δ h i)
    (hi : g i = h i) (hj : g (i + 1) = h (i + 1)) :
    Answer n b p T x δ g i := by
  unfold Answer
  rw [hi, hj]
  exact ha

private theorem complete_option {D s t e : ℕ} {q a : ℝ}
    (hf : Finish A R C x) (hn : n = 2400 + R + 13 * b) (hmax : n ≤ 12000)
    (ho : OptionOK n b p T i D s t) (hg : CubeGain (D - 91) 8 s t)
    (he : e = C + T - (278 * i + (if i < p then 123 else 0)))
    (ha : A (phaseStart n p i) e q a) : PhaseIncrements x (fullBlocks b p i) D s t q a := by
  obtain ⟨_,hD,_,hs,_,hm,hup,hscale,htime⟩ := ho
  have hid : phaseStart n p i = 2400 + R + 13 * (fullBlocks b p i + 1) := by
    unfold fullBlocks at hm ⊢
    unfold phaseStart
    split_ifs at * <;> omega
  have hsmall : phaseStart n p i ≤ n := Nat.sub_le _ _
  rw [hid] at ha hscale hsmall
  exact hf (hsmall.trans hmax) hD hs hup hscale (by omega) hg ha

private theorem prefix_witness (br : Branch A) (hf : Finish A R C x)
    (hn : n = 2400 + R + 13 * b) (hmax : n ≤ 12000) (hb : p + 2 ≤ b)
    {a : ℝ} (h₀ : A n (C + T) δ a) (hk : k ≤ p) :
    ∃ h : ℕ → ℝ, h 0 = 0 ∧ (∀ i < k, Answer n b p T x δ h i) ∧
      (278 * k ≤ T → ∃ z, A (n - 13 * k) (C + T - 278 * k) (δ - h k) z) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, rfl, fun _ h => by omega, fun _ => ⟨a, ?_⟩⟩
    simpa using h₀
  | succ k ih =>
    obtain ⟨h, hz, hprev, hstate⟩ := ih (by omega)
    by_cases he : 278 * (k + 1) ≤ T
    · obtain ⟨z, ha⟩ := hstate (by omega)
      have hsmall : 2400 ≤ n - 13 * (k + 1) := by omega
      rw [show n - 13 * k = n - 13 * (k + 1) + 13 by omega] at ha
      obtain ⟨u,f,v,g,hu,hv,hvle,hg⟩ := br hsmall (by omega) ha
      let H := fun j : ℕ => if j = k + 1 then δ - u else h j
      have hsame (j : ℕ) (hj : j ≤ k) : H j = h j := ite_eq_right (by omega)
      have hnext : H (k + 1) = δ - u := ite_eq_left rfl
      refine ⟨H, (hsame _ (by omega)).trans hz, ?_, fun _ => ⟨f, ?_⟩⟩
      · intro i hi
        rcases (show i ≤ k by omega).eq_or_lt with hie | hi'
        · subst k
          intro D s t ho hc
          refine ⟨v, g, ?_, fun hip => by omega, fun _ => ?_, ?_⟩
          · rw [hsame _ le_rfl]
            exact hvle
          · rw [hnext, hsame _ le_rfl]
            linarith only [hg]
          · apply complete_option hf hn hmax ho hc
              (e := C + T - 278 * i - 123)
            · rw [ite_eq_left (show i < p by omega)]
              omega
            · unfold phaseStart
              rw [ite_eq_left (show i < p by omega)]
              exact hv
        · exact (hprev i hi').agree (hsame i hi'.le) (hsame (i+1) (by omega))
      · rw [hnext, sub_sub_cancel, show C + T - 278 * (k + 1) = C + T - 278 * k - 278 by omega]
        exact hu
    · refine ⟨h,hz,?_,fun h' => (he h').elim⟩
      intro i hi
      rcases (show i ≤ k by omega).eq_or_lt with hie | hi'
      · subst k
        intro D s t ho _
        obtain ⟨_,hD,_,_,_,_,_,_,htime⟩ := ho
        have hl : D ≤ D * (fullBlocks b p i + 1) := Nat.le_mul_of_pos_right D (by omega)
        rw [ite_eq_left (show i < p by omega)] at htime
        omega
      exact hprev i hi'

theorem trajectory (br : Branch A) (hf : Finish A R C x)
    (hc : ∀ {n e : ℕ} {q z : ℝ}, A n e q z → z ≤ 155 * 65536)
    (hn : n = 2400 + R + 13 * b) (hmax : n ≤ 12000) (hb : p + 2 ≤ b)
    {a : ℝ} (h₀ : A n (C + T) δ a) :
    ∃ h : ℕ → ℝ, Trajectory n b p T x δ h := by
  obtain ⟨h, hz, ha, hl⟩ := prefix_witness br hf hn hmax hb h₀ (le_refl p)
  refine ⟨h,hz,?_⟩
  intro i D s t ho hg
  have hi : i ≤ p := ho.1
  rcases hi.eq_or_lt with hie | hi'
  · subst p
    have ht : 278 * i ≤ T := by
      have hh := ho.2.2.2.2.2.2.2.2
      omega
    obtain ⟨z,hz⟩ := hl ht
    refine ⟨δ - h i, z, le_rfl, fun _ => hc hz, fun he => by omega, ?_⟩
    apply complete_option hf hn hmax ho hg (e := C + T - 278 * i)
    · simp
    · simpa [phaseStart] using hz
  exact ha i hi' D s t ho hg

end CollatzLocal.Narrow.Sweep
end
