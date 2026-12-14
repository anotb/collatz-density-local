module

public import Level.Count.Transform.RelaxBase
public import Level.Count.Power.PowerJets
public import Level.Five.SwapPriceRow
import Level.Dyadic.Short
import Level.Dyadic.Center
public import Level.Count.Comparison.ActiveAtoms
public import Level.Count.Comparison.ErrorExcess
public import Level.Count.Base.GateBatchDigits
public import Level.FixedTime.Schedule
public import Level.Count.Transform.RelaxEnergy
public import Level.Count.Comparison.ErrorEvents
public import Level.Count.Comparison.ActiveFamily
public import Level.Count.Forecast.ForecastPowerGrid

/-!
# Passing from the finite envelope to the global gain

Four seed intervals replace the single coarse estimate over the
long plateau. The induction above depth 1157 has the same gain.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax
open Finset CollatzPosDens Five
noncomputable section

variable {s : ℕ} {x : ResidueGroup s}

private theorem power_bridge {d u : ℕ} {D : ℝ} (hd : d ≤ s) (hu : s ≤ u)
    (ha : PowerAt d D) (hb : 184.5 * Weight.P u ≤ D) (hx : IsUnit x) :
    184.5 * Weight.P s * ‖refLawDft s x‖ ≤ 1 := by
  have h := (mul_le_mul_of_nonneg_left (Weight.P_mono hu)
    (by norm_num : (0 : ℝ) ≤ 184.5)).trans hb
  have hD := (mul_pos (by norm_num : (0 : ℝ) < 184.5) (Weight.P_pos s)).trans_le h
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
    (by rw [mul_comm]; exact (le_div_iff₀ hD).mp (ha.mono hd x hx))

private theorem at85 : 11000 ≤ weight 85 := by
  rw [weight_early (by decide)]
  have he : 11000 ≤ earlyWeight 10790 10320 190 85 := by
    rw [earlyWeight, le_div_iff₀ (by unfold earlyDen; positivity)]
    exact_mod_cast (show 11000 * earlyDen 190 85 ≤ earlyNum 10790 10320 190 85 by decide +kernel)
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right he))

private theorem at130 : 48000 ≤ weight 130 := by
  rw [weight_early (by decide)]
  have he : 48000 ≤ earlyWeight 10790 10320 190 130 := by
    rw [earlyWeight, le_div_iff₀ (by unfold earlyDen; positivity)]
    exact_mod_cast (show 48000 * earlyDen 190 130 ≤ earlyNum 10790 10320 190 130 by decide +kernel)
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right he))

private theorem at320 : 300000 ≤ weight 320 := by
  rw [weight_high (by decide),unmarkedWeight_early (by decide),
    le_div_iff₀ (Nat.cast_pos.mpr (unmarkedDen_pos _))]
  exact_mod_cast (show 300000 * unmarkedDen 320 ≤ unmarkedNum 320 by decide +kernel)

theorem Initial.weighted (h : Initial) (hs : 85 ≤ s) (ht : s < 1158) (hx : IsUnit x) :
    184.5 * Weight.P s * ‖refLawDft s x‖ ≤ 1 := by
  rcases lt_or_ge s 130 with h₁ | h₁
  · refine power_bridge hs (by omega : s ≤ 129) (h 85 (by decide)) ?_ hx
    refine le_trans ?_ at85
    rw [Weight.P_first (s := 129) (by decide) (by decide)]
    norm_num [Swap.t]
  rcases lt_or_ge s 190 with h₂ | h₂
  · refine power_bridge h₁ (by omega : s ≤ 189) (h 130 (by decide)) ?_ hx
    refine le_trans ?_ at130
    rw [Weight.P_first (s := 189) (by decide) (by decide)]
    norm_num [Swap.t]
  rcases lt_or_ge s 320 with h₃ | h₃
  · refine power_bridge h₂ (by omega : s ≤ 319) (h 190 (by decide)) ?_ hx
    refine le_trans ?_ (weight_anchor (by decide : 145 ≤ 190))
    rw [Weight.P_middle (s := 319) (by decide) (by decide)]
    norm_num [Weight.mid,Weight.b,Swap.t]
  rcases lt_or_ge s 435 with h₄ | h₄
  · refine power_bridge h₃ (by omega : s ≤ 434) (h 320 (by decide)) ?_ hx
    refine le_trans ?_ at320
    rw [Weight.P_middle (s := 434) (by decide) (by decide)]
    norm_num [Weight.mid,Weight.b,Swap.t]
  have he := (h s ht x hx).trans (one_div_le_one_div_of_le
    (unmarkedWeight_pos s) (show unmarkedWeight s ≤ weight s from le_max_left _ _))
  have hm := (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    (by rw [div_pow,one_pow]; exact (unmarkedWeight_fifths h₄).2 :
      (1 / unmarkedWeight s) ^ 2 ≤ 2.462517 / (s : ℝ) ^ 5)
  have hs' : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,one_pow]
  refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm _ (2.462517 : ℝ)]
  exact prepower h₄ ht

theorem Initial.gain (h : Initial) (hs : 85 ≤ s) (hx : IsUnit x) :
    184.5 * Weight.P s * ‖refLawDft s x‖ ≤ 1 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases lt_or_ge s 1158 with ht | ht
    · exact h.weighted hs ht hx
    let f (u : (ResidueGroup s)ˣ) := ‖refLawDft s (u : ResidueGroup s)‖
    obtain ⟨w, -, hw⟩ := exists_max_image univ f univ_nonempty
    have bound (y : ResidueGroup s) (hy : IsUnit y) : ‖refLawDft s y‖ ≤ f w := by
      obtain ⟨v, rfl⟩ := hy
      exact hw v (mem_univ _)
    refine (mul_le_mul_of_nonneg_left (bound x hx)
      (mul_pos (by norm_num) (Weight.P_pos _)).le).trans ?_
    let V := 184.5 * Weight.P s * f w
    change V ≤ 1
    by_contra! bad
    have hp : 0 < V := zero_lt_one.trans bad
    have hc : ∀ d, 85 ≤ d → d ≤ s → ∀ y : ResidueGroup d, IsUnit y →
        184.5 * Weight.P d * ‖refLawDft d y‖ ≤ V := by
      intro d hd hds y hy
      rcases hds.eq_or_lt with rfl | hlt
      · exact mul_le_mul_of_nonneg_left (bound y hy) (mul_pos (by norm_num) (Weight.P_pos _)).le
      exact (ih _ hlt hd hy).trans bad.le
    have hs' := Weight.P_pos s
    have hA : PowerPrices s (184.5 * Weight.P s / V) := by
      refine ⟨ht, by positivity, (div_le_self (by positivity) bad.le).trans
        (mul_le_mul_of_nonneg_right (by norm_num) hs'.le), ?_⟩
      intro d hd hds y hy
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hp (Weight.P_pos _)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hc d hd hds y hy) hs'.le)
      ring
    have hlt := hA.discount w.isUnit
    change 184.5 * Weight.P s / V * f w < 1 at hlt
    rw [div_mul_eq_mul_div, div_self hp.ne'] at hlt
    exact lt_irrefl _ hlt

theorem Initial.extend (h : Initial) : Profile := by
  intro s x hx
  rcases lt_or_ge s 1158 with ht | ht
  · exact h s ht x hx
  have hs : 435 ≤ s := by omega
  rw [weight_high (by omega)]
  apply le_of_sq_le_sq _ (one_div_nonneg.mpr (unmarkedWeight_pos _).le)
  rw [div_pow,one_pow]
  exact (power_from_gain ht (norm_nonneg _) (h.gain (by omega) hx)).trans
    (unmarkedWeight_fifths hs).1

end
end CollatzLocal.Narrow.Relax
end

/-!
# Prices for the unmarked character from depth 286

The intermediate cuts only need indices below 250 and depth at least
250. The finite estimate uses four lower curves, the last of which
is needed only while the remaining conductor is below 1158.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax
open Finset CollatzPosDens Five Five.Marked Binary Swap
noncomputable section

variable {s u : ℕ} {x : ResidueGroup s} {a : ℤ} {P : ℝ} {f : ℕ → ℂ}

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
    (hs : 286 ≤ s) (hu : u ≤ 323) (hx : x = 2 ^ u * (a : ResidueGroup s))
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

theorem skip_bound (hs : 286 ≤ s) (hu : u ≤ 323) (hx : x = 2 ^ u * (a : ResidueGroup s))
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
end CollatzLocal.Narrow.Relax
end

@[expose] public section
namespace CollatzLocal.Narrow.Relax
open Finset Five
noncomputable section
variable {s : ℕ}

def zed (i : ℕ) : ℕ :=
  if i = 0 then 1303 else if i = 1 then 1084 else if i = 2 then 1032 else 1004

def factor (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 19 else if i = 2 then 800 else 52088

def slopeVal (i : ℕ) : ℝ := (zed i : ℝ) / 1000

theorem slopeVal_one (i : ℕ) : 1 ≤ slopeVal i := by unfold slopeVal zed; split_ifs <;> norm_num

theorem factor_pos (i : ℕ) : 0 < factor i := by unfold factor; split_ifs <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Check the fourth price at the 872 possible larger residual depths.
private theorem plain_curve {r : ℕ} (hr : 286 ≤ r) (ht : r < 1158) :
    (52088 : ℝ) * (1004 / 1000 : ℝ) ^ r ≤ unmarkedWeight r := by
  let test (d : ℕ) := decide
    (52088 ^ 2 * (1004 ^ d) ^ 2 * unmarkedBottom d ≤ unmarkedTop d * (1000 ^ d) ^ 2)
  have hh : test r = true := Swap.checkRange_sound (f := test) (lo := 286) (r := 872)
    (by unfold test; decide +kernel) hr (by omega)
  have hb : 52088 ^ 2 * (1004 ^ r) ^ 2 * unmarkedBottom r ≤
      unmarkedTop r * (1000 ^ r) ^ 2 := of_decide_eq_true hh
  apply le_of_sq_le_sq _ (unmarkedWeight_pos r).le
  rw [mul_pow, div_pow, div_pow, unmarkedWeight_sq]
  change (52088 : ℝ)^2 * ((1004 ^ r)^2 / (1000 ^ r)^2) ≤
    (unmarkedTop r : ℝ) / unmarkedBottom r
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (bottom_pos r)]
  exact_mod_cast hb

theorem weight_geom (s : ℕ) (ht : s < 1158) :
    ∃ i ∈ range 4, (factor i : ℝ) * slopeVal i ^ s ≤ weight s := by
  by_cases hs : s ≤ 145
  · rw [weight_early hs]
    obtain ⟨i, hi, he⟩ := mixed_geom s
    refine ⟨i,hi,le_trans ?_ he⟩
    have hr := mem_range.mp hi
    interval_cases i
    · exact le_rfl
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (by norm_num [factor,offset])
        (pow_nonneg (zero_le_one.trans (slopeVal_one _)) _)
    · change (52088 : ℝ) * (1004 / 1000 : ℝ) ^ s ≤ 359800 * (1000 / 1000 : ℝ) ^ s
      rw [div_self (by norm_num : (1000 : ℝ) ≠ 0),one_pow,mul_one]
      refine le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1004 / 1000) hs)
        (by norm_num)) ?_
      norm_num
  refine ⟨3,by decide,?_⟩
  change (52088 : ℝ) * (1004 / 1000 : ℝ) ^ s ≤ weight s
  by_cases hh : 286 ≤ s
  · rw [weight_high hh]
    exact plain_curve hh ht
  refine le_trans ?_ (weight_anchor (by omega : 145 ≤ s))
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1004 / 1000) (by omega : s ≤ 285))
    (by norm_num)) ?_
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact_mod_cast (show 52088 * 1004 ^ 285 ≤ 162500 * 1000 ^ 285 by decide +kernel)

def upperTest (b A : ℕ) : Prop := unmarkedTop b ≤ A ^ 2 * unmarkedBottom b

def lowerTest (t D : ℕ) : Prop :=
  (145 ≤ t ∧ D ≤ 162500) ∨ (286 ≤ t ∧ D ^ 2 * unmarkedBottom t ≤ unmarkedTop t)

instance (b A : ℕ) : Decidable (upperTest b A) := by unfold upperTest; infer_instance
instance (t D : ℕ) : Decidable (lowerTest t D) := by unfold lowerTest; infer_instance

theorem upperTest.upper {b A : ℕ} (h : upperTest b A) (hs : 286 ≤ s) (hb : s ≤ b) :
    weight s ≤ (A : ℝ) := by
  rw [weight_high hs]
  refine (unmarkedWeight_mono (by omega) hb).trans ?_
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [unmarkedWeight_sq]
  change (unmarkedTop b : ℝ) / unmarkedBottom b ≤ (A : ℝ) ^ 2
  rw [div_le_iff₀ (bottom_pos b)]
  exact_mod_cast (show unmarkedTop b ≤ A ^ 2 * unmarkedBottom b from h)

theorem lowerTest.lower {t D : ℕ} (h : lowerTest t D) (ht : t ≤ s) :
    (D : ℝ) ≤ weight s := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact le_trans (by exact_mod_cast h₂) (weight_anchor (by omega))
  refine le_max_of_le_left (le_trans ?_ (unmarkedWeight_mono (by omega) ht))
  apply le_of_sq_le_sq _ (unmarkedWeight_pos _).le
  rw [unmarkedWeight_sq]
  change (D : ℝ) ^ 2 ≤ (unmarkedTop t : ℝ) / unmarkedBottom t
  rw [le_div_iff₀ (bottom_pos t)]
  exact_mod_cast h₂

end
end CollatzLocal.Narrow.Relax
end

/-!
# A scalar comparison on a rectangle of depths and skips

The binomial error is evaluated at the lower endpoint of prefix length.
The other three charges use the upper endpoint. Integer division rounds
each comparison upward before their sum is compared with one.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax
open Finset Five Five.Marked Orbit
noncomputable section

namespace Tile

def scale : ℕ := 1000000000

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]

def unitCost (n : ℕ) : ℝ := (n : ℝ) / scale

def ratio (n d : ℕ) : ℕ := n / d + 1

theorem ratio_bound {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (n : ℝ) / d ≤ (ratio n d : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (show n / d < ratio n d from Nat.lt_succ_self _)).le

def binom (n j : ℕ) : ℕ :=
  if j ≤ n then n.factorial / (j.factorial * (n-j).factorial) else 0

theorem binom_eq (n j : ℕ) : binom n j = n.choose j := by
  rw [binom]
  split
  next h => exact (Nat.choose_eq_factorial_div_factorial h).symm
  next h => exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def tail (A n j : ℕ) : ℕ :=
  ratio (scale * A * (j + 1) * binom n j) ((2 * j + 1 - n) * 2 ^ n)

theorem tail_upper {n j : ℕ} (h : n < 2 * j + 1) (A : ℕ) :
    (A : ℝ) * powerTailCost n j ≤ unitCost (tail A n j) := by
  rw [unitCost,le_div_iff₀ scale_pos,tail]
  have hd : 0 < 2 * j + 1 - n := by omega
  refine le_trans (le_of_eq ?_) (ratio_bound (by positivity) _)
  rw [binom_eq, powerTailCost,powerRatio,Swap.p]
  push_cast
  ring

def phase (A D M k j : ℕ) : ℕ :=
  let b := 2 * j + 1 - k
  ratio (scale * A * binom k j * (11 * M * 3 ^ j * b * D + 7 * 2 ^ k * (k - j)))
    (2 ^ k * (7 * 2 ^ k * b * D))

theorem phase_upper {D M k j : ℕ} (hD : 0 < D) (hj : j ≤ k) (hk : k < 2 * j + 1) (A : ℕ) :
    (A : ℝ) * powerStopCost D M k j ≤ unitCost (phase A D M k j) := by
  have hd : 0 < 2 * j + 1 - k := by omega
  have h₁ : (0 : ℝ) < ((2 * j + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr hd
  have h₂ : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have he : powerRatio k j - 1 = ((k - j : ℕ) : ℝ) / ((2 * j + 1 - k : ℕ) : ℝ) := by
    rw [powerRatio,div_sub_one h₁.ne', Nat.cast_sub hj, Nat.cast_sub hk.le]
    push_cast
    ring
  rw [unitCost,le_div_iff₀ scale_pos]
  dsimp only [phase]
  refine le_trans (le_of_eq ?_) (ratio_bound (by positivity) _)
  rw [binom_eq,powerStopCost,powerDrift,Swap.p,he]
  push_cast
  field_simp
  ring

def tilt : ℝ := 1075 / 1000

def speedNum (z : ℕ) : ℕ := 2075 * (1075000 + z ^ 2)

def speedDen : ℕ := 4000 * 1075000

theorem speed_eq (i : ℕ) :
    orbitTilt tilt (slopeVal i) = (speedNum (zed i) : ℝ) / speedDen := by
  rw [orbitTilt,tilt,slopeVal,speedNum,speedDen]
  push_cast
  ring

theorem speed_one (i : ℕ) : 1 ≤ orbitTilt tilt (slopeVal i) := by
  have h : 1000 ≤ zed i := by unfold zed; split_ifs <;> decide
  rw [speed_eq,le_div_iff₀ (by norm_num [speedDen]),one_mul]
  exact_mod_cast (show speedDen ≤ speedNum (zed i) from
    le_trans (by decide : speedDen ≤ speedNum 1000)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_left h _) _)))

def source (a A i : ℕ) : ℝ := ((A : ℝ) / (factor i * slopeVal i ^ a)) ^ 2

def charge (A a K v i : ℕ) : ℕ :=
  ratio (scale ^ 2 * A ^ 2 * (1000 ^ a) ^ 2 * v * speedNum (zed i) ^ K)
    (factor i ^ 2 * (zed i ^ a) ^ 2 * priceDen * speedDen ^ K)

theorem charge_upper (A a K v i : ℕ) :
    source a A i * ((v : ℝ) / priceDen) * orbitTilt tilt (slopeVal i) ^ K ≤
      (charge A a K v i : ℝ) / (scale : ℝ) ^ 2 := by
  have ho := factor_pos i
  have hz : 0 < zed i := by unfold zed; split_ifs <;> decide
  have hp : 0 < priceDen := by decide
  have hd : 0 < speedDen := by decide
  rw [le_div_iff₀ (pow_pos scale_pos _),charge]
  refine le_trans (le_of_eq ?_) (ratio_bound (by positivity) _)
  rw [speed_eq,source,slopeVal]
  push_cast
  rw [div_pow (_ : ℝ) _ K, div_pow (_ : ℝ) _ a]
  field_simp

structure Block where
  M : ℕ
  w : ℕ → ℕ
  c : ℕ → ℕ
  v : ℕ → ℕ

def Block.test (B : Block) : Bool :=
  decide (16 ≤ B.M ∧ B.M ≤ 400) && weightsTest B.w B.c &&
    Swap.checkRange (fun i => momentTest B.M B.w (zed i) (B.v i)) 0 4

structure Fee where
  M : ℕ
  v : ℕ → ℕ

def Block.fee (B : Block) : Fee := ⟨B.M,B.v⟩

def Fee.Ready (F : Fee) : Prop :=
  16 ≤ F.M ∧ F.M ≤ 400 ∧ ∃ W : ℕ → ℝ, OrbitWeights 15 energy W ∧
    ∀ i ∈ range 4, orbitMoment F.M W (slopeVal i) ≤ (F.v i : ℝ) / priceDen

theorem Block.sound {B : Block} (h : B.test = true) : B.fee.Ready := by
  rw [Block.test,Bool.and_eq_true,Bool.and_eq_true] at h
  have hm : 16 ≤ B.M ∧ B.M ≤ 400 := of_decide_eq_true h.1.1
  refine ⟨hm.1,hm.2,weights B.w,weights_of_test h.1.2,?_⟩
  intro i hi
  have hv : momentTest B.M B.w (zed i) (B.v i) = true :=
    Swap.checkRange_sound (n := i) h.2 (Nat.zero_le i) (mem_range.mp hi)
  exact moment_of_test (z := zed i) (v := B.v i) (w := B.w) hm.1 hv

structure Cell where
  a : ℕ
  b : ℕ
  lo : ℕ
  hi : ℕ
  A : ℕ
  t : ℕ
  D : ℕ
  j : ℕ
  H : ℕ

def Cell.k (C : Cell) (F : Fee) := C.lo + 16 - F.M

def Cell.K (C : Cell) (F : Fee) := C.hi + 16 - F.M

def Cell.threshold (C : Cell) := C.a - C.t + 1

def Cell.Guard (C : Cell) (F : Fee) : Prop :=
  F.M ≤ C.lo + 16 ∧ 0 < C.D ∧ 0 < C.t ∧ C.t < C.a ∧
  upperTest C.b C.A ∧ lowerTest C.t C.D ∧
  C.j ≤ C.k F ∧ C.k F < 2 * C.j + 1 ∧ 5 * C.j ≤ 3 * (C.k F + 1) ∧
  C.K F < 2 * C.threshold + 1 ∧ C.hi + 16 < 2 * C.a + 1

instance (C : Cell) (F : Fee) : Decidable (C.Guard F) := by unfold Cell.Guard; infer_instance

def Cell.root (C : Cell) (F : Fee) : ℕ :=
  acc (fun i => charge C.A C.a (C.K F) (F.v i) i) 4

def Cell.total (C : Cell) (F : Fee) : ℕ :=
  C.H + phase C.A C.D F.M (C.k F) C.j + tail C.A (C.K F) C.threshold +
    tail C.A (C.hi + 16) C.a

def Cell.test (C : Cell) (F : Fee) : Bool :=
  decide (C.Guard F ∧ C.root F ≤ C.H ^ 2 ∧ C.total F < scale)

theorem Cell.root_bound {C : Cell} {F : Fee} (hr : C.root F ≤ C.H ^ 2) {k : ℕ} (hk : k ≤ C.K F) :
    √(∑ i ∈ range 4, source C.a C.A i * ((F.v i : ℝ) / priceDen) *
      orbitTilt tilt (slopeVal i) ^ k) ≤ unitCost C.H := by
  refine Real.sqrt_le_iff.mpr ⟨by unfold unitCost; positivity,?_⟩
  rw [unitCost,div_pow]
  have hu := (Nat.cast_le (α := ℝ)).mpr hr
  rw [Nat.cast_pow] at hu
  refine le_trans ?_ (div_le_div_of_nonneg_right hu (sq_nonneg _))
  rw [Cell.root,acc_eq,Nat.cast_sum,sum_div]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (charge_upper _ _ _ _ _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (speed_one _) hk)
    (mul_nonneg (sq_nonneg _) (by positivity))

open CollatzPosDens
variable {s u : ℕ} {x : ResidueGroup s} {a : ℤ} {P : ℝ}

structure Price (s : ℕ) (P : ℝ) : Prop where
  hs : 286 ≤ s
  ht : s < 1158
  hp : 0 ≤ P
  hu : P ≤ weight s
  past : ∀ d, d < s → PowerAt d (weight d)
  peak : ∀ y : ResidueGroup s, IsUnit y → P * ‖refLawDft s y‖ ≤ 1

theorem Price.normalized (p : Price s P) (hx : IsUnit x) (k j : ℕ) (hj : j < s) :
    P * price s k j x unmarked ≤ weight s / weight (s - j) := by
  rw [unmarked_price k hj]
  by_cases hz : j = 0
  · subst j
    conv => rhs; rw [Nat.sub_zero,div_self (weight_pos _).ne']
    exact p.peak _ ((unit_shift hx k).map _)
  have he := p.past (s - j) (by omega) (residueReduction (Nat.sub_le s j) (x * 2⁻¹ ^ k))
    ((unit_shift hx k).map _)
  exact (mul_le_mul p.hu he (norm_nonneg _) (weight_pos _).le).trans_eq
    (by rw [← mul_div_assoc,mul_one])

theorem Price.short (p : Price s P) (hx : IsUnit x)
    (hu : u ≤ 323) (he : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    P * ‖refLawDft s x‖ < 1 := by
  rw [← dft_one]
  have hp : P ≤ 30000000 := p.hu.trans
    ((weight_high p.hs).le.trans (high_cap p.hs p.ht))
  refine skip_bound p.hs hu he ha hb unmarked_bounded p.hp hp ?_
  intro k j hj
  have hs := p.hs
  exact (p.normalized hx k j (by omega)).trans
    ((div_le_iff₀ (weight_pos _)).mpr (weight_growth p.hs hj))

theorem Price.regular (p : Price s P) (hx : IsUnit x) {C : Cell} (ha : C.a ≤ s)
    (hb : s ≤ C.b) (hu : upperTest C.b C.A) (k j : ℕ) (hj : j < s) :
    (P * price s k j x unmarked) ^ 2 ≤
      ∑ i ∈ range 4, source C.a C.A i * (slopeVal i ^ 2) ^ j := by
  obtain ⟨i, hi, hbase⟩ := weight_geom (s - j) ((Nat.sub_le _ _).trans_lt p.ht)
  have hz : 0 < slopeVal i := zero_lt_one.trans_le (slopeVal_one i)
  have ho : (0 : ℝ) < factor i := Nat.cast_pos.mpr (factor_pos i)
  have h : P * price s k j x unmarked ≤ (C.A : ℝ) / (factor i * slopeVal i ^ C.a) *
      slopeVal i ^ j := by
    refine (p.normalized hx _ _ hj).trans ?_
    refine (div_le_div₀ (Nat.cast_nonneg C.A) (hu.upper p.hs hb) (by positivity) hbase).trans ?_
    have he : (C.A : ℝ) / (factor i * slopeVal i ^ (s - j)) =
        (C.A : ℝ) / (factor i * slopeVal i ^ s) * slopeVal i ^ j := by
      conv => rhs; rw [show s = s - j + j by omega,pow_add]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (slopeVal_one i) ha) ho.le)) (by positivity)
  have hval := pow_le_pow_left₀ (mul_nonneg p.hp (by unfold price; split <;> positivity)) h 2
  rw [mul_pow ((C.A : ℝ) / (factor i * slopeVal i ^ C.a)) (slopeVal i ^ j),
    ← pow_mul (slopeVal i) j 2,mul_comm j 2,pow_mul (slopeVal i) 2 j] at hval
  exact hval.trans (single_le_sum (f := fun r => source C.a C.A r * (slopeVal r ^ 2) ^ j)
    (fun r _ => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) _)) hi)

def Cell.Inside (C : Cell) (s u : ℕ) : Prop :=
  C.a ≤ s ∧ s ≤ C.b ∧ C.lo ≤ u ∧ u ≤ C.hi

theorem Cell.sound {C : Cell} {F : Fee} (h : C.test F = true) (hF : F.Ready)
    (hn : OrbitBound 15 400 energy) (p : Price s P) (hx : IsUnit x)
    (hc : C.Inside s u) (he : x = 2 ^ u * (a : ResidueGroup s))
    (ha : Odd a) (hb : 2 ^ (u + 1) * |a| ≤ (3 : ℤ) ^ s) :
    P * ‖refLawDft s x‖ < 1 := by
  have ht : C.Guard F ∧ C.root F ≤ C.H ^ 2 ∧ C.total F < scale := of_decide_eq_true h
  obtain ⟨⟨hm,hd,ht',hta,hu,hl,hj,hj',hj'',hk',ha'⟩,hr,ht⟩ := ht
  obtain ⟨hm₁,hm₂,W,hw,hv⟩ := hF
  obtain ⟨ha₀,hb₀,hu₀,hu₁⟩ := hc
  let k := u + 16 - F.M
  have hk : k + F.M = u + 16 := by dsimp only [k]; omega
  have hk₀ : C.k F ≤ k := by unfold Cell.k; omega
  have hk₁ : k ≤ C.K F := by unfold Cell.K; omega
  have hd' : (0 : ℝ) < C.D := Nat.cast_pos.mpr hd
  have hP : P ≤ (C.A : ℝ) := p.hu.trans (hu.upper p.hs hb₀)
  have hT : C.threshold ≤ s := by unfold Cell.threshold; omega
  have hs : C.t < s := hta.trans_le ha₀
  have hstop (i : ℕ) (_ : i ≤ k) (hi : i < C.threshold) :
      price s k i x unmarked ≤ 1 / (C.D : ℝ) := by
    rw [unmarked_price k (by omega : i < s)]
    unfold Cell.threshold at hi
    have hd'' : C.t ≤ s - i := by omega
    exact ((p.past C.t hs).mono hd'' _ ((unit_shift hx k).map _)).trans
      (one_div_le_one_div_of_le hd' (hl.lower le_rfl))
  rw [← dft_one]
  refine (orbit_bound (hn.mono hm₂) hw hm₁ hk he ha hb unmarked_bounded p.hp
    (c := source C.a C.A) (v := fun i => (F.v i : ℝ) / priceDen) (z := slopeVal)
    (fun i (_ : i ∈ range 4) => sq_nonneg _) hv (fun _ _ => by positivity)
    (p.regular hx ha₀ hb₀ hu _) hT hd' (by norm_num [tilt] : 0 < tilt) hstop).trans_lt ?_
  have hp₁ : P * avg k (powerStop C.D F.M k) ≤ unitCost (phase C.A C.D F.M (C.k F) C.j) := by
    refine le_trans ?_ (phase_upper hd hj hj' _)
    refine mul_le_mul hP ((powerStop_anti _ _ hk₀).trans (powerStop_upper hd' hj hj' hj''))
      (avg_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
    unfold powerStop powerDrift
    exact le_min (by positivity) (by positivity)
  have hp₂ : P * avg k (powerDrop C.threshold) ≤ unitCost (tail C.A (C.K F) C.threshold) := by
    refine le_trans ?_ (tail_upper hk' _)
    exact mul_le_mul hP ((powerDrop_mono le_rfl hk₁).trans (powerDrop_upper _ _ hk'))
      (avg_nonneg fun _ _ => powerDrop_nonneg _ _) (Nat.cast_nonneg _)
  have hp₃ : P * avg (k + F.M) (powerDrop s) ≤ unitCost (tail C.A (C.hi + 16) C.a) := by
    refine le_trans ?_ (tail_upper ha' _)
    exact mul_le_mul hP ((powerDrop_mono ha₀ (by omega : k + F.M ≤ C.hi + 16)).trans
      (powerDrop_upper _ _ ha')) (avg_nonneg fun _ _ => powerDrop_nonneg _ _) (Nat.cast_nonneg _)
  refine (add_le_add (add_le_add (add_le_add (Cell.root_bound hr hk₁) hp₁) hp₂) hp₃).trans_lt ?_
  simp only [unitCost,← add_div,← Nat.cast_add]
  rw [div_lt_one scale_pos]
  exact_mod_cast ht

def Defended (a b lo hi : ℕ) : Prop :=
  ∀ s u : ℕ, a ≤ s → s ≤ b → lo ≤ u → u ≤ hi → 200 * (u + 1) < 317 * s →
    ∃ (F : Fee) (C : Cell), F.Ready ∧ C.test F = true ∧ C.Inside s u

def Covers (C : Cell) (a b lo hi : ℕ) : Prop :=
  C.a ≤ max a (200 * (lo + 1) / 317 + 1) ∧ b ≤ C.b ∧ C.lo ≤ lo ∧
    min hi ((317 * b - 1) / 200 - 1) ≤ C.hi

instance (C : Cell) (a b lo hi : ℕ) : Decidable (Covers C a b lo hi) := by
  unfold Covers
  infer_instance

theorem empty {a b lo hi : ℕ} (h : b < a ∨ hi < lo ∨ 317 * b ≤ 200 * (lo + 1)) :
    Defended a b lo hi := by
  intro s u hs hs' hu hu' hsu
  omega

theorem leaf {a b lo hi : ℕ} {F : Fee} (hf : F.Ready) (C : Cell)
    (h : C.test F = true ∧ Covers C a b lo hi) : Defended a b lo hi := by
  intro s u hs hs' hu hu' hsu
  refine ⟨F,C,hf,h.1,?_⟩
  have h₁ := h.2
  unfold Covers at h₁
  unfold Cell.Inside
  omega

theorem splitDepth {a b lo hi : ℕ} (t : ℕ) (left : Defended a t lo hi)
    (right : Defended (t + 1) b lo hi) : Defended a b lo hi := by
  intro s u hs hs' hu hu' hsu
  rcases le_or_gt s t with ht | ht
  · exact left _ _ hs ht hu hu' hsu
  exact right _ _ ht hs' hu hu' hsu

theorem splitSkip {a b lo hi : ℕ} (t : ℕ) (left : Defended a b lo t)
    (right : Defended a b (t + 1) hi) : Defended a b lo hi := by
  intro s u hs hs' hu hu' hsu
  rcases le_or_gt u t with ht | ht
  · exact left _ _ hs hs' hu ht hsu
  exact right _ _ hs hs' ht hu' hsu

def Grid : Prop := Defended 286 1157 324 1832

theorem Price.discount (p : Price s P) (hx : IsUnit x)
    (grid : Grid) (hen : OrbitBound 15 400 energy) : P * ‖refLawDft s x‖ < 1 := by
  have hs := p.hs
  have ht := p.ht
  obtain ⟨v,a,ha,hb,_,_,he⟩ := Binary.center (by omega) x hx
  have hy := (Swap.s0_le_iff.mp (Swap.s0_centered (by omega : 15 ≤ s) ha hb)).2
  rcases le_or_gt v 323 with hv | hv
  · exact p.short hx hv he ha hb
  obtain ⟨F,C,hF,hC,hi⟩ := grid s v hs (by omega) hv (by omega) hy
  exact Cell.sound hC hF hen p hx hi he ha hb

theorem finite_of_early (h : Early) (grid : Grid) (hen : OrbitBound 15 400 energy) :
    Initial := by
  intro s ht
  induction s using Nat.strong_induction_on with
  | h s ih =>
    rcases le_or_gt s 145 with hl | hl
    · rw [weight_early hl]
      exact h s hl
    rcases lt_or_ge s 286 with hm | hm
    · have he : weight s = mixedWeight 145 := by
        rw [weight_flat (by omega) (by omega),← weight_flat (by decide : 145 ≤ 145) (by decide),
          weight_early le_rfl]
      rw [he]
      exact (h 145 le_rfl).mono hl.le
    intro x hx
    let f (u : (ResidueGroup s)ˣ) := ‖refLawDft s (u : ResidueGroup s)‖
    obtain ⟨w, -, hw⟩ := exists_max_image univ f univ_nonempty
    have bound (y : ResidueGroup s) (hy : IsUnit y) : ‖refLawDft s y‖ ≤ f w := by
      obtain ⟨v, rfl⟩ := hy
      exact hw v (mem_univ _)
    apply (bound _ hx).trans
    by_contra! bad
    have hp := weight_pos s
    have hf : 0 < f w := lt_trans (one_div_pos.mpr hp) bad
    have hP : Price s (1 / f w) := by
      refine ⟨hm,ht,(one_div_pos.mpr hf).le,?_,?_,?_⟩
      · rw [div_le_iff₀ hf,mul_comm]
        exact ((div_lt_iff₀ hp).mp bad).le
      · intro d hd
        exact ih _ hd (by omega)
      intro y hy
      exact (mul_le_mul_of_nonneg_left (bound y hy) (one_div_pos.mpr hf).le).trans_eq
        (one_div_mul_cancel hf.ne')
    have hlt := hP.discount w.isUnit grid hen
    change 1 / f w * f w < 1 at hlt
    rw [one_div_mul_cancel hf.ne'] at hlt
    exact lt_irrefl _ hlt

end Tile
end
end CollatzLocal.Narrow.Relax
end

/-!
# Finite conditions for the renewal and generation bounds

The schedule is an ordered list of indices into the common band table.
A band may end beyond its requested conductor interval. Shortening the
last interval preserves its spectral upper bound.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax.Assessment
open Finset CollatzPosDens.Level.FixedTime Paid CollatzLocal.Narrow.Renew

def height (c : ℕ) : ℕ := if c = 2 then 2400 else if c = 4 then 2500 else 8200

def radius (a : Atom) : ℕ := a.r - a.H / 2

def Valid (c m n N : ℕ) (I : ℕ → ℕ) : Prop :=
  0 < N ∧ (atom (I 0)).m = m ∧
    ∀ i < N,
      let a := atom (I i)
      I i < 400 ∧ a.c = c ∧ 0 < a.H ∧ a.H ≤ height c ∧ a.l ≤ a.r ∧
      a.r ≤ a.H ∧ a.r < a.m ∧ a.m < a.n ∧ a.m < n ∧
      (if i + 1 < N then a.n = (atom (I (i + 1))).m ∧ a.H ≤ (atom (I (i + 1))).H
       else n ≤ a.n) ∧
      (c = 12 → a.l = winLo a.H (radius a) ∧ a.r = winHi a.H (radius a) ∧
        16 * a.H ≤ radius a ^ 2)

noncomputable def charge (c : ℕ) (a : Atom) : ℝ :=
  if c = 12 then 1 / 2 ^ 44 else a.b / 2 ^ 48

noncomputable def after (V : ℕ → ℝ) (m n d : ℕ) : ℝ :=
  if d = 0 then 1 else min 1 ((((n - m + 319) / 320 : ℕ) : ℝ) * V (m - d))

noncomputable def hitFee (V : ℕ → ℝ) (c m n : ℕ) : ℝ :=
  ∑ d ∈ range (height c + 1), (Batch.digit (hit c) d : ℝ) / 2 ^ 48 * after V m n d

def Priced (V : ℕ → ℝ) (c m n k : ℕ) (E b : ℝ) : Prop :=
  ∃ (N : ℕ) (I : ℕ → ℕ), Valid c m n N I ∧
    (∑ i ∈ range N, ((atom (I i)).e / (2 : ℝ) ^ 60) ^ 2) ≤ E ∧
    (∑ i ∈ range N, charge c (atom (I i))) +
      lateFee k (atom (I 0)).H + hitFee V c m n ≤ b

def Ledger (V : ℕ → ℝ) : Prop :=
  (∀ s, 0 ≤ V s) ∧ 1 ≤ V 0 ∧
    ∀ s, 0 < s → V (s - 1) ≤ V s ∨
      ∃ E b, Priced V 2 s (s + 320) (67 * s / 100) E b ∧ √E / 2 + b ≤ V s

end CollatzLocal.Narrow.Relax.Assessment
end

/-!
# Charging the law at a first crossing

A prefix with d ones sees the comparison at conductors reduced by d.
The residual number of ones is at most 67 percent of the reduced
starting conductor. Thus only strictly earlier nodes of the renewal
table are needed. The variations telescope over all head times.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax.Assessment
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Paid HeadRow
open CollatzLocal.Narrow.Renew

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
  have hq (v : BWord) (hv : v ∈ CollatzLocal.Narrow.Renew.future A u) : ones v ≤ q - ones u :=
    (hh.2 v hv).1.trans (Nat.sub_le_sub_right hk _)
  refine (variation_le_mass s n (f := part q A u) (bT_nonneg (refHead_nonneg _ _))).trans ?_
  rw [part, residueAvg_bT (by omega)]
  have ht : residueAvg (q - ones u)
      (refHead (q - ones u) (CollatzLocal.Narrow.Renew.future A u)) ≤ 1 :=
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

end CollatzLocal.Narrow.Relax.Assessment
end

/-!
# Renewal inequality from the finite table

On the first head, release all restrictions whose stopping word is too
long. On each conductor interval, retain the selected counts and apply
the energy estimate. The barrier term only sees first crossings between
the previous and current binary head times.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax.Assessment
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Paid CollatzLocal.Narrow.Renew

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
    (hc : Coeff c) (hj : j < 67)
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
  exact priced_bound check hv (fun r _ => hv.valid check r) hc hp ha (markCount hj) le_rfl

end CollatzLocal.Narrow.Relax.Assessment
end

/-!
# First 144 scalar comparisons with the shorter unmarked profile

The first two price columns use the new renewal bounds through 66.
The native penalty is unchanged. Separate ratios for the first
three parents permit a direct comparison at every later step.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Relax.Scalar

set_option linter.style.longLine false in
def e (j : ℕ) : ℕ := if j < 67 then ForecastLedger.read 0x659e645300006274c0db000075087236000074e31a52000088e7a816000083c2158900009c62037a00009b25bfae0000b8cb19ea0000b21b32e90000da1d473f0000dbb8fc4200010e3a929c00010a746847000158fa603000016623d5930001e29a57b20001de48e4460002c39add8b0002caa8385d0004401c62c300044aed973f00050485df04000523858eda0005d80393290005afca68dc00066cb7cf480006ceda860e000799a9fe3400073135472c000779cfb2a20007070e93a200071ad8b2c10006ad7bdd4b00069eec500d0006469f487e00061d073f600008ae4713200008e83f14cc0008b854f71d0008c0261d8b000848cf8cd30008873b448d0004a1d35ff000045d0b675600044e99871f0004b1bb1ce00004cc2f84ad000516fc7225000533f711cf0006420191dd0006c9b175c20007aba94b8a000839d26d4d000a6e788fcd000bf17ca552000e15f98b84000fbd6152b30014398571c800170f09f5c8001a6b34522f001c7264b3520015c44d97e4001854acb283001b6b47d833001c6956455b001fabe3ef4a j else ForecastPower.e j

set_option linter.style.longLine false in
def f (j : ℕ) : ℕ := if j < 67 then ForecastLedger.read 0x745da8c400006315ded200006dd79c9a00005f23b6cd00005be32aa800005ae0514a000056d94dd0000057043d2900005378538c00004811142400004ed9452100004480000200004219e6dc0000429f281800003dad4a4a00003ed6897100003e23f4c100003e54b98f000039dcc9ad00003cad548800003934215900003300ba90000037007e4200003098a4d300002f8232db000030c7479500002f9f03e3000030bbc42e00002e436fc100002fa1bc7b00002cf99285000030b6949800002d621d09000031f235fc00002d2dc41a00002f76d68300002d1c1d8e000005f34587000005edf366000357f6b77d000361423b3e000373494dcb00035d27779d0005ea0468040005c49a59c60005d2ba84290005c2ff28490005cb82f88e0005df1c33f50006181761340006852656f50006cc3687530007332dcde5000738abba170008115e984f000a0daf2bd7000d6c33a8d600123b7d95310013dd567846001463c165f20014f4125d7e0014fda6beb300311bad36aa00359321e416003b6e3f34c9003df9c97753003b61c959d8 j else ForecastPower.f j

set_option linter.style.longLine false in
def y (j : ℕ) : ℕ := ForecastLedger.read 0xf0ea8764b000f0ece811e000f0efbc214000f0f258561000f0f5a98b0000f0f8dcca9000f0fcc03c3000f1005280a000f104f6bdf000f109705ca000f10ef3f76000f11400214000f11aa79f4000f12111612000f12908f67000f13050c28000f139fd4ab000f1434f405000f14eeefd5000f1598c22c000f167b1a39000f17552d57000f1865836c000f195e0f96000f1aa98d34000f1be8e2a5000f1d7780e8000f1ee3569b000f20c7cf5c000f229a8441000f24e043a1000f26f359d9000f29b4d085000f2c5c52e1000f2fa905db000f32acb10b000f36aa755e000f3a82a1cd000f3f45e9b6000f43a0a633000f495f02fd000f4ee6b6df000f55bcb660000f5bfc8c54000f64310c2f000f6c17977b000f75d1212e000f7eb8167c000f8a5e27da000f95944b3c000fa35790d5000faff1dcfa000fc05c10db000fd02824ac000fe37ac11f000ff5309a5d00100c2338d2001022426cc700103d31b35a001055df3979001075bba89d001094753b810010b9fbfd560010dc89ab4b00110928695a00116ca6b90c0011c4a149e100121d1a5b1500127ae660280012da645c25001340f3c2e90013a79b6bca001418107a0200148b367dcb00150932dd21001587cca50100161587f36e0016c3a816c00017594d38790017dcfa70ee001871f6a24f0018f89bf4d10019833f5a4a001a0b98f234001a98ef07dc001b26984304001bbbce11a0001c43edf5b2001ce2129565001d776e101a001e1e37d295001ec5a37481001f87c8d5d5002052e86993002151e3dd60002254bc5d640023b951f54200252d0dc21300274e4d62ae00297ea415f5002c1bcd90a9002ed6f1a73f00320420c271003539b944600038effff8c0003cfd6d28a100419d297c900046212832b4004aed7114b4004f93a406ae00545f3e262e0059028fb997005dbb9556d800625d9faf2a006710e82068006dc80eb0760074eed42e19007f82722b7e008a602da28300951df2339200a031438e1700aa68a7a37c00b456263aae00be5fa7b9e300c8d9215c0400d398e2668f00dee0de054d00eaac84c94200f844043116010703cdce5a011793361ee7012953fb11e2013f7f7413a8015ab529f7bd017da717cf6701a98106746a01e07119ab37021f91c1eb910268d44a6dff02bc352c0b8e031fd34089880390b2352000045fdf5f064904e5b41656280566df7747c2 j

set_option linter.style.longLine false in
def u (j : ℕ) : ℕ := ForecastLedger.read 0x4676680348af467663cb4cb046765e6d656b4676598e0160467652e8a4fd46764c83b9e346764464bd1046763d03f829467632f95920467629500cc346761d10f5ee467611ef4fbc467602d3b6fa4675f449e16e4675e1e792d54675d12e88164675ba8df5d04675a4c731304675895229e546757053c56946754ea3a01e46752e35e5ad46750570d1de4674e04eff1b4674ae71b3a746747e7251344674424a093646740b7633054673c227efb846737b96a6564673236d17654672d309d68a467267ffb090467200fa1653467180c30dd446710bc49ece467070a9ff56466fdb67b193466f226bb7d0466e79822321466d9aa20236466cc44d30af466bbb6fe202466ac9a9921a46698c2762bc46685ae609eb4666e38bd06e46658c9365094663cc509c9e46621dc7e1c546600e2bf17e465e2c38104b465bb9afeaf74659607082b1465682dc39984653e4b6e8d3465082cec207464d433e2caa4649525446294645ba0dabf846411a869a5e463cab142d7146374fbd363946326d5800d1462c2e01f7624625cc6fcb1a46208ed96e79461b95ae021a46159cac57a3460f999b81ee46086dbd502246017a65055d45f9080e705145f08df3ea9845e674a66d8645dcb0fb825e45d0d49ee2f545c4cfe207e645c0635473e445bc27af0c8445b72782f9ce45b237803bcd45ac8290804945a7021b57a545a08f6de711459a28f02d1c45929d88d66c458b6067c52e45828c69b7974579b2afdd01456ee24c3c0d45643721012f45567fabf5054548436f13d645352b43b22145223e160dd64506602c9cbb44ea38ed149144bf7e9d179a44945e5474944461fa19402a442e664906d343f3c6a3145e43bab7f3b431437a4926977e433603e196c442e9d4fa38fb42a1b943b4c84256ca2d27ef421052e4cf0341c9190bb67041862042db864143bdd9f6ea4104cc2a4b7b40c77cc5b42d4070a80baf6640178fa6ec083fbd045e8d693f62219f2abd3f0bd63a5cb43eb330c237953e7ef47c10313e4d8d6fad0f3e1ca8b5e1b03de7f46798a73db22f0971573d796a10c7f03d3f4a52b4a63cfa311cab0f3caf83f78a283c5b9c2cc8df3c022148c9c63b91bf3493753b1042a6f26a3a75fab3d66c39c65969063d38e83cdc1c2737ed42b71c6536d01e998911359ea903c92a3493e24ea398336b006dc664321d61601f9d30c34a37f2bc2f4b31874000 j

noncomputable def coeff (j : ℕ) : ℝ := e j / (1000000000000 : ℝ)
noncomputable def fixed (j : ℕ) : ℝ := f j / (1000000000000 : ℝ)
noncomputable def lower (j : ℕ) : ℝ := y j / (1000000000000 : ℝ)
noncomputable def upper (j : ℕ) : ℝ := u j / (1000000000000 : ℝ)

theorem later {j : ℕ} (hj : 67 ≤ j) :
    coeff j = ForecastPower.coeff j ∧ fixed j = ForecastPower.fixed j := by
  rw [coeff,e,fixed,f,ite_eq_right (not_lt.mpr hj),ite_eq_right (not_lt.mpr hj)]
  exact ⟨rfl,rfl⟩

theorem fixed_nonneg (j : ℕ) : 0 ≤ fixed j := by unfold fixed; positivity

private theorem initial :
    y 0 = 5939393939394 ∧ y 1 = 5384615384616 ∧ y 2 = 4809815950921 ∧
    y 3 = 3920000000000 ∧ u 0 = 52000000000000 ∧
    e 0 = 136027828042 ∧ e 1 = 122026345819 ∧ e 2 = 117763987507 ∧
    f 0 = 255043656152 ∧ f 1 = 266183735123 ∧ f 2 = 255252706505 := by
  decide +kernel

theorem coeff_nonneg (j : ℕ) : 0 ≤ coeff j := by unfold coeff; positivity

def pass (j : ℕ) : Bool :=
  decide (u j + 10 * e j + f j ≤ u (j + 1) ∧ u (j + 1) ≤ 78000000000000 ∧
    30000000000 ≤ y (j + 1) ∧ (j < 3 ∨
      (y (j + 1) + f j ≤ y j ∧ e j ^ 2 * y (j - 3) ≤
        1000000000000 * (y j - (y (j + 1) + f j)) ^ 2)))

def scan : ℕ → Bool
  | 0 => true
  | j + 1 => pass j && scan j

private theorem of_scan {n : ℕ} (h : scan n = true) (j : ℕ) (hj : j < n) : pass j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | lt
    · exact h.1
    · exact ih h.2 lt

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
-- Check the lower and upper recurrences together on all 144 generations.
theorem checked (j : ℕ) (hj : j < 144) : pass j = true :=
  of_scan (n := 144) (by decide +kernel) j hj

theorem endpoint :
    y 144 = 64670430795 ∧ u 144 = 77474365130927 ∧
    5 * y 141 ≤ 6 * y 144 ∧ 5 * y 142 ≤ 6 * y 144 ∧ 5 * y 143 ≤ 6 * y 144 := by
  decide +kernel

private theorem charge {v w a b p : ℕ} (h : w + b ≤ v)
    (hs : a ^ 2 * p ≤ 1000000000000 * (v - (w + b)) ^ 2) :
    (w : ℝ) / 1000000000000 + ((a : ℝ) / 1000000000000 *
      Real.sqrt ((p : ℝ) / 1000000000000) + (b : ℝ) / 1000000000000) ≤
      (v : ℝ) / 1000000000000 := by
  have hu : (a : ℝ) ^ 2 * p ≤
      1000000000000 * ((v - (w + b) : ℕ) : ℝ) ^ 2 := by exact_mod_cast hs
  have hl : (a : ℝ) * Real.sqrt ((p : ℝ) / 1000000000000) ≤
      ((v - (w + b) : ℕ) : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by positivity) (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hu]
  rw [Nat.cast_sub h, Nat.cast_add] at hl
  linarith only [hl]

theorem upper_row (j : ℕ) (hj : j < 144) :
    upper j + 10 * coeff j + fixed j ≤ upper (j + 1) ∧
    upper (j + 1) ≤ 78 := by
  have h := checked j hj
  rw [pass, decide_eq_true_eq] at h
  have h₁ : (u j : ℝ) + 10 * e j + f j ≤ u (j + 1) := by exact_mod_cast h.1
  have h₂ : (u (j + 1) : ℝ) ≤ 78000000000000 := by exact_mod_cast h.2.1
  unfold upper coeff fixed
  constructor <;> linarith only [h₁, h₂]

private theorem lower_pos (j : ℕ) (hj : j ≤ 144) : 0 < lower j := by
  cases j with
  | zero =>
    have hu := initial.1
    norm_num [lower, hu]
  | succ j =>
    have h := checked j hj
    rw [pass, decide_eq_true_eq] at h
    have hv : (30000000000 : ℝ) ≤ y (j + 1) := by exact_mod_cast h.2.2.1
    unfold lower
    linarith only [hv]

private theorem debit (j : ℕ) (hl : 3 ≤ j) (hj : j < 144) :
    lower (j + 1) + (coeff j * Real.sqrt (lower (j - 3)) + fixed j) ≤ lower j := by
  have h := checked j hj
  rw [pass, decide_eq_true_eq] at h
  obtain ⟨h₁, h₂⟩ := h.2.2.2.resolve_left (not_lt.mpr hl)
  exact charge h₁ h₂

private theorem young_forecast {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.sqrt b ≤ a * b + 1 / (4 * a) := by
  have hp : 0 < 4 * a := by positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  nlinarith only [sq_nonneg (2 * a * Real.sqrt b - 1),
    congrArg (fun x : ℝ => 4 * a ^ 2 * x) (Real.sq_sqrt hb)]

structure Start (M : ℕ → ℝ) : Prop where
  floor : 3.92 ≤ M 3
  first : 0.66 * M 0 ≤ M 3
  second : 0.728 * M 1 ≤ M 3
  third : 0.815 * M 2 ≤ M 3

private theorem entrance {M B : ℕ → ℝ}
    (hs : 5.02 ≤ M 0 - forecastPenalty B) (hb : ∀ j < 3, 0 ≤ B j)
    (step : ∀ j < 3, M j - M (j + 1) ≤ coeff j * Real.sqrt (B j) + fixed j) :
    Start M := by
  obtain ⟨_, _, _, _, _, e₀, e₁, e₂, f₀, f₁, f₂⟩ := initial
  have h₀ := step 0 (by decide)
  have h₁ := step 1 (by decide)
  have h₂ := step 2 (by decide)
  simp only [coeff, fixed, e₀, e₁, e₂, f₀, f₁, f₂] at h₀ h₁ h₂
  norm_num at h₀ h₁ h₂
  have b₀ := hb 0 (by decide)
  have b₁ := hb 1 (by decide)
  have b₂ := hb 2 (by decide)
  unfold forecastPenalty at hs
  have h (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : j < 3) :=
    young_forecast ha (hb j hj)
  have h0 := h 0.30 (by norm_num) 0 (by decide)
  have h1 := h 0.30 (by norm_num) 1 (by decide)
  have h2 := h 0.30 (by norm_num) 2 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hs, h₀, h₁, h₂, b₀,b₁,b₂, h0,h1,h2]
  · linarith only [hs, h₀, h₁, h₂, b₀,b₁,b₂,
      h 0.102 (by norm_num) 0 (by decide), h 0.102 (by norm_num) 1 (by decide),
      h 0.102 (by norm_num) 2 (by decide)]
  · linarith only [hs, h₀, h₁, h₂, b₀,b₁,b₂, h0,
      h 0.0816 (by norm_num) 1 (by decide), h 0.0816 (by norm_num) 2 (by decide)]
  · linarith only [hs, h₀, h₁, h₂, b₀,b₁,b₂, h0,h1, h 0.0555 (by norm_num) 2 (by decide)]

structure Input (M B : ℕ → ℝ) : Prop where
  delay : ∀ j < 254, B (j + 3) ≤ M j
  step : ∀ j < 144, |M (j + 1) - M j| ≤ coeff j * Real.sqrt (B j) + fixed j

namespace Input

variable {M B : ℕ → ℝ}

private def Scaled (M : ℕ → ℝ) (j : ℕ) (c : ℝ) : Prop :=
  1 ≤ c ∧ M j = lower j * c ∧ ∀ i ≤ j, M i ≤ lower i * c

private theorem scale_start (h₀ : Start M) : ∃ c, Scaled M 3 c := by
  have ha : 0.66 * M 0 ≤ M 3 := h₀.first
  have hb : 0.728 * M 1 ≤ M 3 := h₀.second
  have hc : 0.815 * M 2 ≤ M 3 := h₀.third
  have hd : 3.92 ≤ M 3 := h₀.floor
  obtain ⟨hy₀, hy₁, hy₂, hy₃, _⟩ := initial
  refine ⟨M 3 / 3.92, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num), one_mul]
    exact hd
  · norm_num [lower, hy₃]
    ring
  · intro i hi
    interval_cases i <;> norm_num [lower, hy₀, hy₁, hy₂, hy₃]
    all_goals linarith only [ha, hb, hc, hd]

private theorem scale_step {c : ℝ} {j : ℕ} (h : Input M B)
    (hl : 3 ≤ j) (hu : j < 144) (hc : Scaled M j c) :
    lower (j + 1) * c ≤ M (j + 1) := by
  obtain ⟨hc, hm, hp⟩ := hc
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hy := (lower_pos (j - 3) (by omega)).le
  have hd : B j ≤ M (j - 3) := by
    simpa only [Nat.sub_add_cancel hl] using h.delay (j - 3) (by omega)
  have hs : Real.sqrt (B j) ≤ Real.sqrt (lower (j - 3)) * c := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hc₀, ?_⟩
    rw [mul_pow, Real.sq_sqrt hy]
    exact (hd.trans (hp _ (Nat.sub_le _ _))).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [hc] : c ≤ c ^ 2) hy)
  have hf := le_mul_of_one_le_right (fixed_nonneg j) hc
  have he := mul_le_mul_of_nonneg_left hs (coeff_nonneg j)
  have hr := mul_le_mul_of_nonneg_right (debit j hl hu) hc₀
  have hs₀ := h.step j hu
  rw [abs_sub_comm] at hs₀
  have hd₀ := (le_abs_self _).trans hs₀
  linarith only [hm, hd₀, hf, he, hr]

private theorem scales (h : Input M B) (h₀ : Start M) (j : ℕ) (hl : 3 ≤ j) (hu : j ≤ 144) :
    ∃ c, Scaled M j c := by
  induction j, hl using Nat.le_induction with
  | base => exact scale_start h₀
  | succ j hj ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    have hy := lower_pos (j + 1) hu
    let d := M (j + 1) / lower (j + 1)
    have hcd : c ≤ d := (le_div_iff₀ hy).mpr
      ((mul_comm _ _).trans_le (h.scale_step hj (by omega) hc))
    have he : M (j + 1) = lower (j + 1) * d := (mul_div_cancel₀ _ hy.ne').symm
    refine ⟨d, hc.1.trans hcd, he, fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl | hi
    · exact he.le
    exact (hc.2.2 i (by omega)).trans
      (mul_le_mul_of_nonneg_left hcd (lower_pos i (by omega)).le)

theorem start (h : Input M B) (hs : 5.02 ≤ M 0 - forecastPenalty B)
    (hb : ∀ j < 3, 0 ≤ B j) : 0.031 ≤ M 144 ∧ ∀ j, 141 ≤ j → j < 144 → M j ≤ 1.2 * M 144 := by
  have h₀ : Start M := by
    refine entrance hs hb fun i hi => ?_
    have h' := h.step i (by omega)
    rw [abs_sub_comm] at h'
    exact (le_abs_self _).trans h'
  obtain ⟨c, hc, hm, hp⟩ := h.scales h₀ 144 (by decide) le_rfl
  have hc₀ := zero_le_one.trans hc
  refine ⟨?_, ?_⟩
  · rw [hm]
    refine le_trans ?_ (le_mul_of_one_le_right (lower_pos 144 le_rfl).le hc)
    norm_num [lower, endpoint.1]
  · intro j hl hu
    have hz : 5 * y j ≤ 6 * y 144 := by
      obtain ⟨_, _, h₁, h₂, h₃⟩ := endpoint
      interval_cases j <;> assumption
    have hz' : (5 : ℝ) * y j ≤ 6 * y 144 := by exact_mod_cast hz
    rw [hm]
    refine (hp j hu.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hc₀
    unfold lower
    linarith only [hz']

theorem cap (h : Input M B) (h₀ : M 0 ≤ 52) (hB : ∀ i < 3, B i ≤ 100) :
    ClockStart M 78 := by
  have hm (j : ℕ) (hj : j ≤ 144) : M j ≤ upper j ∧ M j ≤ 78 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero =>
        have hu := initial.2.2.2.2.1
        refine ⟨?_, h₀.trans (by norm_num)⟩
        norm_num [upper, hu]
        linarith only [h₀]
      | succ j =>
        have hb : B j ≤ 100 := by
          rcases lt_or_ge j 3 with hl | hl
          · exact hB j hl
          have hd := h.delay (j - 3) (by omega)
          rw [Nat.sub_add_cancel hl] at hd
          exact hd.trans ((ih (j - 3) (by omega) (by omega)).2.trans (by norm_num))
        have hs : Real.sqrt (B j) ≤ 10 :=
          Real.sqrt_le_iff.mpr ⟨by norm_num, hb.trans (by norm_num)⟩
        have he := mul_le_mul_of_nonneg_left hs (coeff_nonneg j)
        have hu := upper_row j (by omega)
        have ht : M (j + 1) ≤ upper (j + 1) := by
          linarith only [(ih j (by omega) (by omega)).1,
            (le_abs_self _).trans (h.step j (by omega)), he, hu.1]
        exact ⟨ht, ht.trans hu.2⟩
  exact ⟨by norm_num, (hm 144 le_rfl).2,
    fun j _ hj => (hm j hj.le).2.trans (by norm_num)⟩

end Input
end CollatzLocal.Narrow.Relax.Scalar
end
