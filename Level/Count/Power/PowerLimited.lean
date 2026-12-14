module

public import Level.Count.Power.PowerMain
public import Level.Count.Power.PowerCut
public import Level.Five.SwapPriceRow
import Level.Dyadic.Short

/-!
# Truncating unmarked prices below 250 letters

The first 165 signs only request prices within their own length.
At intermediate skips we pay a separate binomial tail above the cap.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset CollatzPosDens Five Five.Marked Binary Swap
noncomputable section

private theorem limited_append_le {s k m : ℕ} (hm : 0 < m) {x : ResidueGroup s} {a : ℤ}
    (hx : x = 2 ^ (k + m - 1) * (a : ResidueGroup s)) (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) {P : ℝ} (hP : 0 ≤ P) {f : ℕ → ℂ}
    (hp : ∀ n i, i ≤ k + m → P * price s n i x f ≤ t ^ i * R (s - i)) (i : ℕ) (hi : i ≤ k) :
    (∑ j ∈ range (m + 1), P * packetPrice s k m i j x f) / 2 ^ m ≤
      t ^ i * (A m (s - i) + B m * 3 ^ i / 2 ^ k) := by
  refine le_trans ?_ (packet_le hm hx ha hb i (s - i))
  refine div_le_div_of_nonneg_right (sum_le_sum fun j hj => ?_) (by positivity)
  have h := hp (k + m) (i + j) (Nat.add_le_add hi (mem_range_succ_iff.mp hj))
  rw [Nat.sub_sub]
  by_cases hd : 4 ≤ s - (i + j)
  · rw [ite_eq_left hd, packetPrice_eq (by omega : i + j < s), mul_left_comm,
      mul_comm (t ^ (i + j))]
    rw [R, ite_eq_left hd, mul_one] at h
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · rw [ite_eq_right hd]
    refine (mul_le_mul_of_nonneg_left (packetPrice_le s k m i j x f) hP).trans ?_
    rw [mul_left_comm, mul_left_comm (t ^ (i + j))]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

/-- The marked character is bounded by the cost in (6) at the actual depth. -/
private theorem limited_swap {s k m : ℕ} (hm : 0 < m) {x : ResidueGroup s} {a : ℤ}
    (hx : x = 2 ^ (k + m - 1) * (a : ResidueGroup s)) (ha : Odd a)
    (hb : 2 ^ (k + m) * |a| ≤ (3 : ℤ) ^ s) {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P)
    (hp : ∀ n i, i ≤ k + m → P * price s n i x f ≤ t ^ i * R (s - i)) :
    P * ‖dft s x f‖ ≤ cost m k s := by
  refine (two_cuts_le (k := k) (m := m) x hf hP (fun i hi => hp k i (by omega))
    (fun i hi => limited_append_le hm hx ha hb hP hp i hi)).trans_eq ?_
  rw [cost]
  refine sum_congr rfl fun i _ => ?_
  rw [p, mul_assoc, mul_min_of_nonneg _ _ (by unfold t; positivity : 0 ≤ t ^ i)]

variable {s u : ℕ} {x : ResidueGroup s} {a : ℤ} {P : ℝ} {f : ℕ → ℂ}

private theorem limited_odd (hs : 15 ≤ s) (ha : Odd a) (hb : 2 * |a| ≤ (3 : ℤ) ^ s)
    (hf : Bounded f) (hp : 0 ≤ P)
    (hw : ∀ n j, j < 250 → P * price s n j (a : ResidueGroup s) f ≤ Swap.t ^ j) :
    P * ‖dft s (a : ResidueGroup s) f‖ < 1 := by
  have h0 : ‖packet s 2 0 (a : ResidueGroup s)‖ = 1 := by
    rw [packet, show part 2 0 = {[false, false]} by decide, sum_singleton, AddChar.norm_apply]
  have h2 : ‖packet s 2 2 (a : ResidueGroup s)‖ = 1 := by
    rw [packet, show part 2 2 = {[true, true]} by decide, sum_singleton, AddChar.norm_apply]
  have hq := short_phase s (-a) ha.neg (by rwa [abs_neg])
  rw [Int.cast_neg, neg_mul] at hq
  have ht := short_total s (a : ResidueGroup s)
  rw [totalWeight, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, h0, h2] at ht
  have he := congrArg norm (grouped_before (by omega : 2 < s) (a : ResidueGroup s) hf)
  rw [norm_mul, norm_pow, Complex.norm_ofNat] at he
  have hc : (2 : ℝ)^2 * (P * ‖dft s (a : ResidueGroup s) f‖) ≤
      ∑ j ∈ range (2+1), ‖packet s 2 j (a : ResidueGroup s)‖ * Swap.t ^ j := by
    rw [mul_left_comm, he]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hp).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range_succ_iff.mp hj
    have hc := hw 2 j (by omega)
    rw [price, ite_eq_left (by omega : j < s)] at hc
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero, h0, h2, Swap.t] at hc
  linarith only [hc, ht, hq]

theorem limited_short (hs : 15 ≤ s) (hu : u ≤ 164) (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) (hf : Bounded f) (hp : 0 ≤ P)
    (hw : ∀ n j, j < 250 → P * price s n j x f ≤ Swap.t ^ j) :
    P * ‖dft s x f‖ < 1 := by
  rcases Nat.eq_zero_or_pos u with rfl | hu'
  · rw [pow_zero, one_mul] at hx
    subst x
    exact limited_odd hs ha (by simpa using hb) hf hp hw
  have h₁ : 2 ≤ u+1 := by omega
  have hm : 0 < Swap.suffix (u+1) :=
    lt_of_lt_of_le (by decide : 0 < 2) (Swap.suffix_bounds h₁).1
  have hn := Nat.sub_add_cancel (Swap.suffix_bounds h₁).2
  refine lt_of_le_of_lt ?_ (Swap.cost_lt h₁ (by omega) (Swap.s0_centered hs ha hb))
  refine limited_swap (k := u+1-Swap.suffix (u+1)) hm (by rwa [hn]) ha (by rwa [hn]) hf hp ?_
  intro n j hj
  exact (hw n j (by omega)).trans
    (le_mul_of_one_le_right (pow_pos Weight.t_pos _).le (Swap.one_le_R _))

open CollatzPosDens.Level.FixedTime

private theorem limited_suffix {s u k M r i : ℕ} {A E : ℝ}
    (h : Kraw.IntermediateCut M r A E) (hn : k + M = u + (r + 1))
    {x : ResidueGroup s} {a : ℤ} (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    {f : ℕ → ℂ} (hf : Bounded f) {P : ℝ} (hP : 0 ≤ P)
    (hs : 250 ≤ s) (hreg : ∀ j, j < 250 → P * price s (k + M) j x f ≤ Medium.c u * Swap.t ^ j)
    (hi : i ≤ k) (hlive : i < s) :
    P * price s k i x f ≤ Medium.c u * Swap.t ^ i * (A + E * 3 ^ i / 2 ^ k) +
      P * avg M (fun l => if 250 ≤ i + l then 1 else 0) := by
  obtain ⟨w, hw⟩ : (part k i).Nonempty := card_pos.mp (by
    rw [part, bin_card]
    exact Nat.choose_pos hi)
  obtain ⟨hw, he⟩ := mem_filter.mp hw
  have hw' := mem_allWords.mp hw
  subst i
  let T : Set ℕ := {l | ones w + l < 250}
  have hT (l : ℕ) (_hl : l ≤ M) (hlT : l ∈ T) : ones w + l < s := by
    change ones w + l < 250 at hlT
    omega
  have hM : r + 1 ≤ M := by have := h.ratio_lt; omega
  let off (l : ℕ) : ℝ := P * (if 250 ≤ ones w + l then 1 else 0)
  have hoff (l : ℕ) (_hl : l ≤ M) : 0 ≤ off l := by unfold off; split <;> positivity
  have hbad (l : ℕ) (_hl : l ≤ M) (hlT : l ∉ T) :
      P * price s (k + M) (ones w + l) x f ≤ off l := by
    change ¬ones w + l < 250 at hlT
    unfold off
    rw [ite_eq_left (le_of_not_gt hlT)]
    exact mul_le_mul_of_nonneg_left (hf.price_le_one ..) hP
  rw [price, ite_eq_left hlive, ← avg_mul]
  refine (retained_suffix hn hM hx hf hP hw' hT off hoff hbad).trans (add_le_add ?_ le_rfl)
  have hc : 0 ≤ Medium.c u := by unfold Medium.c Medium.b Swap.t; positivity
  have hu := (freq_unit s (r + 1) ha).mul ((Kraw.three_unit _).pow (ones w))
  refine (h.suffix hu (angle_le hb) hc w (Kraw.indicator_bound
    (W := fun l => Medium.c u * (41 / 40) ^ (ones w + l))
    (fun _ _ => mul_nonneg hc (pow_nonneg (by norm_num) _)) ?_)).trans_eq ?_
  · intro l hl hlT
    rw [norm_scaled (hT l hl hlT) _ _ _ hP]
    change ones w + l < 250 at hlT
    exact hreg _ hlT
  · rw [hw', Swap.t]

private theorem limited_tail {n : ℕ} (hn : n ≤ 333) (_hp : 0 ≤ P) (hp' : P ≤ 30000000) :
    P * avg n (powerDrop 250) ≤ 1 / 1000 := by
  have h : avg n (powerDrop 250) ≤ (2 : ℝ) ^ 333 / 3 ^ 250 := by
    rw [le_div_iff₀ (by positivity),mul_comm,← avg_mul]
    calc
      _ ≤ avg n (fun j => (3 : ℝ) ^ j) := by
        refine avg_mono fun j _ => ?_
        rw [powerDrop]
        split
        next h => rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) h
        rw [mul_zero]
        positivity
      _ ≤ _ := by
        rw [power_avg_exp,show (1 + 3 : ℝ) / 2 = 2 by norm_num]
        exact pow_le_pow_right₀ (by norm_num) hn
  refine (mul_le_mul hp' h (avg_nonneg fun _ _ => powerDrop_nonneg _ _) (by norm_num)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show 30000000 * (2 : ℕ) ^ 333 * 1000 ≤ 1 * 3 ^ 250 by decide +kernel)

private theorem limited_medium {k M r A E : ℕ} (hv : Medium.Valid u k (k + M) A E)
    (h : Kraw.IntermediateCut M r ((A : ℝ) / 10000) E)
    (hn : k + M = u + (r + 1)) (hn' : k + M ≤ 333) (hk : k < 250)
    (hs : 329 ≤ s) (hu : u ≤ 323) (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    (hf : Bounded f) (hP : 0 ≤ P) (hP' : P ≤ 30000000)
    (hw : ∀ n j, j < 250 → P * price s n j x f ≤ Swap.t ^ j) :
    P * ‖dft s x f‖ < 1 := by
  have hd : Medium.d u = 0 := by unfold Medium.d Medium.s₀; omega
  have hc : Medium.c u = 1 := by rw [Medium.c,hd,pow_zero]
  have hbase := Medium.cost_valid hv (by omega : 4 ≤ s)
    (by unfold Medium.s₀; omega) (P := 0) (by unfold Swap.t; positivity)
  simp only [Medium.cost, Medium.low, hd, Nat.not_lt_zero, ite_false, mul_zero,
    sum_const_zero, zero_mul, add_zero] at hbase
  have hreg (n j : ℕ) (hj : j < 250) :
      P * price s n j x f ≤ Medium.c u * Swap.t ^ j := by
    rw [hc,one_mul]
    exact hw _ _ hj
  have hbound (i : ℕ) (hi : i ≤ k) :
      P * price s k i x f ≤ Medium.c u * Swap.t ^ i *
          min 1 ((A : ℝ) / 10000 + E * 3 ^ i / 2 ^ k) +
        P * avg M (fun l => powerDrop 250 (i + l)) := by
    rcases le_total 1 ((A : ℝ) / 10000 + E * 3 ^ i / 2 ^ k) with hstop | hcont
    · rw [min_eq_left hstop, mul_one]
      exact (hreg k _ (by omega)).trans (le_add_of_nonneg_right
        (mul_nonneg hP (avg_nonneg fun _ _ => powerDrop_nonneg _ _)))
    rw [min_eq_right hcont]
    exact limited_suffix h hn hx ha hb hf hP (by omega) (hreg _) hi (by omega)
  have hn₀ : ‖dft s x f‖ ≤ avg k (fun i => price s k i x f) := norm_dft_le s k x hf
  refine (mul_le_mul_of_nonneg_left hn₀ hP).trans_lt ?_
  rw [← avg_mul]
  refine (avg_mono hbound).trans_lt ?_
  rw [avg_add,avg_mul,avg_pair k M (powerDrop 250)]
  exact (add_le_add hbase (limited_tail hn' hP hP')).trans_lt (by norm_num)

theorem limited_skip (hs : 329 ≤ s) (hu : u ≤ 323) (hx : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s)
    (hf : Bounded f) (hP : 0 ≤ P) (hP' : P ≤ 30000000)
    (hw : ∀ n j, j < 250 → P * price s n j x f ≤ Swap.t ^ j) :
    P * ‖dft s x f‖ < 1 := by
  by_cases h : u ≤ 164
  · exact limited_short (by omega) h hx ha hb hf hP hw
  by_cases h₁ : u ≤ 240
  · refine limited_medium (r := 7) (Medium.valid63 (by omega) h₁) ?_ (by omega) (by omega)
      (by omega) hs hu hx ha hb hf hP hP' hw
    rw [Nat.cast_ofNat,Nat.cast_ofNat,show (645 : ℝ) / 10000 = 0.0645 by norm_num]
    exact Kraw.cut63
  by_cases h₂ : u ≤ 290
  · refine limited_medium (r := 8) (Medium.valid126 (by omega) h₂) ?_ (by omega) (by omega)
      (by omega) hs hu hx ha hb hf hP hP' hw
    rw [Nat.cast_ofNat,Nat.cast_ofNat,show (724 : ℝ) / 10000 = 0.0724 by norm_num]
    exact Kraw.cut126
  refine limited_medium (r := 9) (Medium.valid158 (by omega) (by omega)) ?_ (by omega) (by omega)
    (by omega) hs hu hx ha hb hf hP hP' hw
  rw [Nat.cast_ofNat,Nat.cast_ofNat,show (894 : ℝ) / 10000 = 0.0894 by norm_num]
  exact Kraw.cut158

end
end CollatzLocal.Narrow
end

/-!
# The finite comparison envelope

For the final block use one of four geometric estimates, chosen by
the remaining depth. For shorter cuts we use the ratio to the actual
weight. The anchor at 190 bridges the interval up to depth 328.
-/

@[expose] public section
namespace CollatzLocal.Narrow
open Finset Five
noncomputable section

variable {s j d : ℕ}

def earlyPeak (s : ℕ) : ℝ := max (earlyWeight 10840 10450 122 s)
    (max (earlyWeight 10815 10400 145 s) (earlyWeight 10790 10320 190 s))

theorem earlyPeak_fixed (hs : 190 ≤ s) : earlyPeak s = earlyPeak 190 := by
  have he (a b k : ℕ) (hk : k ≤ 190) : earlyWeight a b k s = earlyWeight a b k 190 := by
    have hz : localSeed s = 69390 := by unfold localSeed; split <;> omega
    unfold earlyWeight earlyNum earlyDen
    rw [hz, min_eq_right (by omega : 69 ≤ s - 16), min_eq_right (by omega : k ≤ s),
      min_eq_right hk]
    rfl
  rw [earlyPeak,he _ _ _ (by decide),he _ _ _ (by decide),he _ _ _ (by decide)]
  rfl

theorem earlyPeak_bounds : 359800 ≤ earlyPeak 190 ∧ earlyPeak 190 ≤ 360000 := by
  have hu (a b k : ℕ) (hh : earlyNum a b k 190 ≤ 360000 * earlyDen k 190) :
      earlyWeight a b k 190 ≤ 360000 := by
    rw [earlyWeight,div_le_iff₀ (by unfold earlyDen; positivity)]
    exact_mod_cast hh
  constructor
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [earlyWeight,le_div_iff₀ (by unfold earlyDen; positivity)]
    exact_mod_cast (show 359800 * earlyDen 190 190 ≤ earlyNum 10790 10320 190 190 by
      decide +kernel)
  exact max_le (hu _ _ _ (by decide +kernel))
    (max_le (hu _ _ _ (by decide +kernel)) (hu _ _ _ (by decide +kernel)))

theorem unmarkedWeight_step (hs : 85 ≤ s) :
    unmarkedWeight s ≤ unmarkedWeight (s + 1) ∧
      unmarkedWeight (s + 1) ≤ Swap.t * unmarkedWeight s := by
  rcases lt_or_ge s 435 with h | h
  · have he : unmarkedWeight (s + 1) = (10185 / 10000) * unmarkedWeight s := by
      rw [unmarkedWeight_early (by omega : s + 1 ≤ 435), unmarkedWeight_early h.le]
      unfold unmarkedNum unmarkedDen
      rw [min_eq_right (by omega : 1 ≤ s + 1), min_eq_right (by omega : 1 ≤ s),
        min_eq_right (by omega : 14 ≤ s + 1 - 1), min_eq_right (by omega : 14 ≤ s - 1),
        min_eq_right (by omega : 70 ≤ s + 1 - 15), min_eq_right (by omega : 70 ≤ s - 15),
        min_eq_left (by omega : s + 1 ≤ 435), min_eq_left h.le,
        min_eq_left (by omega : s + 1 - 85 ≤ 350), min_eq_left (by omega : s - 85 ≤ 350),
        show s + 1 - 85 = s - 85 + 1 by omega, pow_succ (10185 : ℕ), pow_succ (10000 : ℕ)]
      push_cast
      ring
    rw [he,Swap.t]
    constructor <;> linarith only [unmarkedWeight_pos s]
  have hs' : (435 : ℝ) ≤ s := by exact_mod_cast h
  have hh : (s : ℝ) + 1 ≤ 436 / 435 * s := by linarith only [hs']
  constructor
  · apply le_of_sq_le_sq _ (unmarkedWeight_pos _).le
    rw [unmarkedWeight_late h,unmarkedWeight_late (by omega : 435 ≤ s + 1)]
    gcongr
    omega
  apply le_of_sq_le_sq _ (mul_nonneg Weight.t_pos.le (unmarkedWeight_pos _).le)
  rw [mul_pow, unmarkedWeight_late h,unmarkedWeight_late (by omega : 435 ≤ s + 1),
    mul_left_comm,← mul_div_assoc (Swap.t ^ 2),Nat.cast_add,Nat.cast_one]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) hh 5).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num [Swap.t]) (by positivity)

theorem unmarkedWeight_mono (hd : 85 ≤ d) (h : d ≤ s) : unmarkedWeight d ≤ unmarkedWeight s := by
  induction s, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (unmarkedWeight_step (by omega)).1

theorem unmarked_growth (hd : 85 ≤ d) (h : d ≤ s) :
    unmarkedWeight s ≤ Swap.t ^ (s - d) * unmarkedWeight d := by
  induction s, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show k + 1 - d = k - d + 1 by omega, pow_succ',mul_assoc]
    exact (unmarkedWeight_step (by omega)).2.trans (mul_le_mul_of_nonneg_left ih Weight.t_pos.le)

theorem unmarked_crossing : unmarkedWeight 328 ≤ 359800 ∧
    360000 ≤ unmarkedWeight 329 ∧ unmarkedWeight 329 ≤ 361000 := by
  rw [unmarkedWeight_early (by decide : 328 ≤ 435),unmarkedWeight_early (by decide : 329 ≤ 435),
    div_le_iff₀ (Nat.cast_pos.mpr (unmarkedDen_pos _)),
    le_div_iff₀ (Nat.cast_pos.mpr (unmarkedDen_pos _)),
    div_le_iff₀ (Nat.cast_pos.mpr (unmarkedDen_pos _))]
  exact_mod_cast (show unmarkedNum 328 ≤ 359800 * unmarkedDen 328 ∧
      360000 * unmarkedDen 329 ≤ unmarkedNum 329 ∧ unmarkedNum 329 ≤ 361000 * unmarkedDen 329 by
    decide +kernel)

theorem unmarked_cap (hs : 329 ≤ s) (ht : s < 1158) : unmarkedWeight s ≤ 30000000 := by
  refine (unmarkedWeight_mono (by omega) (by omega : s ≤ 1157)).trans ?_
  apply le_of_sq_le_sq _ (by norm_num)
  rw [unmarkedWeight_sq,div_le_iff₀ (by exact_mod_cast
    (show 0 < unmarkedDen 1157 ^ 2 * 435 ^ 5 from by have := unmarkedDen_pos 1157; positivity))]
  exact_mod_cast (show unmarkedNum 1157 ^ 2 * max 1157 435 ^ 5 ≤
    30000000 ^ 2 * (unmarkedDen 1157 ^ 2 * 435 ^ 5) by decide +kernel)

theorem mixed_high (hs : 329 ≤ s) : mixedWeight s = unmarkedWeight s := by
  change max _ (earlyPeak s) = _
  rw [earlyPeak_fixed (by omega),max_eq_left]
  exact earlyPeak_bounds.2.trans (unmarked_crossing.2.1.trans (unmarkedWeight_mono (by decide) hs))

theorem mixed_flat (hs : 190 ≤ s) (ht : s ≤ 328) : mixedWeight s = earlyPeak 190 := by
  change max _ (earlyPeak s) = _
  rw [earlyPeak_fixed hs,max_eq_right]
  exact (unmarkedWeight_mono (by omega) ht).trans (unmarked_crossing.1.trans earlyPeak_bounds.1)

theorem mixed_anchor (hs : 190 ≤ s) : 359800 ≤ mixedWeight s := by
  change _ ≤ max _ (earlyPeak s)
  exact le_max_of_le_right (by rw [earlyPeak_fixed hs]; exact earlyPeak_bounds.1)

def slope (i : ℕ) : ℕ :=
  if i = 0 then 1303 else if i = 1 then 1084 else if i = 2 then 1032 else 1000

def offset (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 19 else if i = 2 then 900 else 359800

def slopeR (i : ℕ) : ℝ := (slope i : ℝ) / 1000

theorem slopeR_one (i : ℕ) : 1 ≤ slopeR i := by unfold slopeR slope; split_ifs <;> norm_num

theorem offset_pos (i : ℕ) : 0 < offset i := by unfold offset; split_ifs <;> decide

theorem mixed_geom (s : ℕ) :
    ∃ i ∈ range 4, (offset i : ℝ) * slopeR i ^ s ≤ mixedWeight s := by
  have he (i a b k : ℕ)
      (h : offset i * slope i ^ s * earlyDen k s ≤ earlyNum a b k s * 1000 ^ s) :
      (offset i : ℝ) * slopeR i ^ s ≤ earlyWeight a b k s := by
    rw [earlyWeight,slopeR,div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity)
      (by unfold earlyDen; positivity)]
    exact_mod_cast h
  by_cases h : s ≤ 16
  · refine ⟨0,by decide,le_max_of_le_right (le_max_of_le_left (he _ _ _ _ ?_))⟩
    exact (show ∀ d ≤ 16, offset 0 * slope 0 ^ d * earlyDen 122 d ≤
      earlyNum 10840 10450 122 d * 1000 ^ d by decide +kernel) _ h
  by_cases h₁ : s ≤ 85
  · refine ⟨1,by decide,le_max_of_le_right (le_max_of_le_left (he _ _ _ _ ?_))⟩
    exact (show ∀ d ≤ 85, 16 < d → offset 1 * slope 1 ^ d * earlyDen 122 d ≤
      earlyNum 10840 10450 122 d * 1000 ^ d by decide +kernel) _ h₁ (by omega)
  by_cases h₂ : s ≤ 190
  · refine ⟨2,by decide,le_max_of_le_right
      (le_max_of_le_right (le_max_of_le_right (he _ _ _ _ ?_)))⟩
    exact (show ∀ d ≤ 190, 85 < d → offset 2 * slope 2 ^ d * earlyDen 190 d ≤
      earlyNum 10790 10320 190 d * 1000 ^ d by decide +kernel) _ h₂ (by omega)
  refine ⟨3,by decide,?_⟩
  simpa [offset,slopeR,slope] using mixed_anchor (by omega : 190 ≤ s)

theorem mixed_middle (hs : 145 ≤ s) : 162500 ≤ mixedWeight s := by
  refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
  have hz : localSeed s = 69390 := by unfold localSeed; split <;> omega
  have he : earlyWeight 10815 10400 145 s = earlyWeight 10815 10400 145 145 := by
    unfold earlyWeight earlyNum earlyDen
    rw [hz, min_eq_right (by omega : 69 ≤ s - 16), min_eq_right hs]
    rfl
  rw [he,earlyWeight,le_div_iff₀ (by unfold earlyDen; positivity)]
  exact_mod_cast (show 162500 * earlyDen 145 145 ≤ earlyNum 10815 10400 145 145 by decide +kernel)

theorem mixed_start (hs : 80 ≤ s) (ht : s < 145) : 10000 ≤ mixedWeight s := by
  refine le_max_of_le_right (le_max_of_le_left ?_)
  rw [earlyWeight,le_div_iff₀ (by unfold earlyDen; positivity)]
  have h : 10000 * earlyDen 122 s ≤ earlyNum 10840 10450 122 s :=
    (show ∀ d < 145, 80 ≤ d → 10000 * earlyDen 122 d ≤ earlyNum 10840 10450 122 d by
      decide +kernel) _ ht hs
  exact_mod_cast h

theorem mixed_growth (hs : 329 ≤ s) (hj : j < 250) :
    mixedWeight s ≤ Swap.t ^ j * mixedWeight (s - j) := by
  rw [mixed_high hs]
  by_cases h : 329 ≤ s - j
  · rw [mixed_high h]
    simpa only [Nat.sub_sub_self (by omega : j ≤ s)] using
      unmarked_growth (d := s - j) (by omega) (Nat.sub_le s j)
  have step (n : ℕ) (hn : s - 329 + n ≤ j) {B : ℝ} (hB : B ≤ mixedWeight (s - j))
      (h₁ : 361000 ≤ Swap.t ^ n * B) : unmarkedWeight s ≤ Swap.t ^ j * mixedWeight (s - j) := by
    refine (unmarked_growth (by decide : 85 ≤ 329) hs).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ Weight.t_gt_one.le hn) (mixedWeight_pos _).le)
    rw [pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (unmarked_crossing.2.2.trans
      (h₁.trans (mul_le_mul_of_nonneg_left hB (pow_pos Weight.t_pos _).le)))
      (pow_pos Weight.t_pos _).le
  by_cases h₁ : 190 ≤ s - j
  · exact step 1 (by omega) (mixed_anchor h₁) (by norm_num [Swap.t])
  by_cases h₂ : 145 ≤ s - j
  · exact step 40 (by omega) (mixed_middle h₂) (by norm_num [Swap.t])
  exact step 180 (by omega) (mixed_start (by omega) (by omega)) (by norm_num [Swap.t])

def unmarkedTop (d : ℕ) : ℕ := unmarkedNum d ^ 2 * max d 435 ^ 5

def unmarkedBottom (d : ℕ) : ℕ := unmarkedDen d ^ 2 * 435 ^ 5

def largeEnough (b A : ℕ) : Prop := unmarkedTop b ≤ A ^ 2 * unmarkedBottom b

def smallEnough (t D : ℕ) : Prop :=
  (145 ≤ t ∧ D ≤ 162500) ∨ (190 ≤ t ∧ D ≤ 359800) ∨
    (329 ≤ t ∧ D ^ 2 * unmarkedBottom t ≤ unmarkedTop t)

instance (b A : ℕ) : Decidable (largeEnough b A) := by unfold largeEnough; infer_instance
instance (t D : ℕ) : Decidable (smallEnough t D) := by unfold smallEnough; infer_instance

theorem bottom_pos (d : ℕ) : (0 : ℝ) < unmarkedBottom d := by
  have h := unmarkedDen_pos d
  unfold unmarkedBottom
  positivity

theorem largeEnough.upper {b A : ℕ} (h : largeEnough b A) (hs : 329 ≤ s) (hb : s ≤ b) :
    mixedWeight s ≤ (A : ℝ) := by
  rw [mixed_high hs]
  refine (unmarkedWeight_mono (by omega) hb).trans ?_
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [unmarkedWeight_sq]
  change (unmarkedTop b : ℝ) / unmarkedBottom b ≤ (A : ℝ) ^ 2
  rw [div_le_iff₀ (bottom_pos b)]
  exact_mod_cast (show unmarkedTop b ≤ A ^ 2 * unmarkedBottom b from h)

theorem smallEnough.lower {t D : ℕ} (h : smallEnough t D) (ht : t ≤ s) :
    (D : ℝ) ≤ mixedWeight s := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact le_trans (by exact_mod_cast h₂) (mixed_middle (by omega))
  · exact le_trans (by exact_mod_cast h₂) (mixed_anchor (by omega))
  refine le_max_of_le_left (le_trans ?_ (unmarkedWeight_mono (by omega) ht))
  apply le_of_sq_le_sq _ (unmarkedWeight_pos _).le
  rw [unmarkedWeight_sq]
  change (D : ℝ) ^ 2 ≤ (unmarkedTop t : ℝ) / unmarkedBottom t
  rw [le_div_iff₀ (bottom_pos t)]
  exact_mod_cast h₂

end
end CollatzLocal.Narrow
end
