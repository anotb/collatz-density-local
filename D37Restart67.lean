module

public import D37RestartScalar
public import D37RestartClock
public import Level.Five.GateNarrowForecastPowerApply

/-! Start the archived forecast ledger at 67 and retain its three delayed
    comparisons from dates 64, 65 and 66. The first mark may now have
    duration through 14606. This proof uses no prices before date 67. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Restart
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

section Propagate
open ForecastPower

def Lower67 (m : ℕ → ℝ) : Prop :=
  ForecastPower.lower 67 ≤ m 67 ∧
    ∀ i, 64 ≤ i → i < 67 → m i * ForecastPower.lower 67 ≤ m 67 * ForecastPower.lower i

def Upper67 (m b : ℕ → ℝ) : Prop :=
  m 67 ≤ ForecastPower.upper 67 ∧ ∀ i, 67 ≤ i → i < 70 → b i ≤ 100

structure Bounds67 (M B : ℕ → ℝ) : Prop where
  delay : ∀ j, 25 ≤ j → j < 254 → B (j + 3) ≤ M j
  step : ∀ j, 67 ≤ j → j < 144 → |M (j + 1) - M j| ≤ coeff j * Real.sqrt (B j) + fixed j

namespace Bounds67
variable {M B : ℕ → ℝ}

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

private theorem lower_pos (j : ℕ) (hj : j ≤ 144) : 0 < lower j := by
  cases j with
  | zero =>
    have hu := ForecastLedger.initial.1
    norm_num [lower, y, hu]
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

private def Scaled (M : ℕ → ℝ) (j : ℕ) (c : ℝ) : Prop :=
  1 ≤ c ∧ M j = lower j * c ∧ ∀ i, 64 ≤ i → i ≤ j → M i ≤ lower i * c

private theorem scale_start (h₀ : Lower67 M) : ∃ c, Scaled M 67 c := by
  have hp := lower_pos 67 (by decide)
  have he : M 67 = ForecastPower.lower 67 * (M 67 / ForecastPower.lower 67) := (mul_div_cancel₀ _ hp.ne').symm
  refine ⟨M 67 / ForecastPower.lower 67, ?_, ?_, fun i hi hu => ?_⟩
  · rw [le_div_iff₀ hp, one_mul]
    exact h₀.1
  · exact he
  rcases hu.eq_or_lt with rfl | hu
  · exact he.le
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm (ForecastPower.lower i)]
  exact h₀.2 i hi hu

private theorem scale_step {c : ℝ} {j : ℕ} (h : Bounds67 M B)
    (hl : 67 ≤ j) (hu : j < 144) (hc : Scaled M j c) :
    lower (j + 1) * c ≤ M (j + 1) := by
  obtain ⟨hc, hm, hp⟩ := hc
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hy := (lower_pos (j - 3) (by omega)).le
  have hd : B j ≤ M (j - 3) := by
    simpa only [Nat.sub_add_cancel (by omega : 3 ≤ j)] using h.delay (j - 3) (by omega) (by omega)
  have hs : Real.sqrt (B j) ≤ Real.sqrt (lower (j - 3)) * c := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) hc₀, ?_⟩
    rw [mul_pow, Real.sq_sqrt hy]
    exact (hd.trans (hp _ (by omega) (Nat.sub_le _ _))).trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [hc] : c ≤ c ^ 2) hy)
  have hf := le_mul_of_one_le_right (fixed_nonneg j) hc
  have he := mul_le_mul_of_nonneg_left hs (coeff_nonneg j)
  have hr := mul_le_mul_of_nonneg_right (debit j (by omega) hu) hc₀
  have hs₀ := h.step j (by omega) hu
  rw [abs_sub_comm] at hs₀
  have hd₀ := (le_abs_self _).trans hs₀
  linarith only [hm, hd₀, hf, he, hr]

private theorem scales (h : Bounds67 M B) (h₀ : Lower67 M) (j : ℕ) (hl : 67 ≤ j) (hu : j ≤ 144) :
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
    refine ⟨d, hc.1.trans hcd, he, fun i h₁ hi => ?_⟩
    rcases hi.eq_or_lt with rfl | hi
    · exact he.le
    exact (hc.2.2 i h₁ (by omega)).trans
      (mul_le_mul_of_nonneg_left hcd (lower_pos i (by omega)).le)

theorem scaled (h : Bounds67 M B) (h₀ : Lower67 M) (j : ℕ) (hl : 67 ≤ j) (hu : j ≤ 144) :
    ∃ c : ℝ, 1 ≤ c ∧ M j = lower j * c ∧ ∀ i, 64 ≤ i → i ≤ j → M i ≤ lower i * c :=
  h.scales h₀ j hl hu

theorem start (h : Bounds67 M B) (h₀ : Lower67 M) :
    0.031 ≤ M 144 ∧ ∀ j, 141 ≤ j → j < 144 → M j ≤ 1.2 * M 144 := by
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
    refine (hp j (by omega) hu.le).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hc₀
    unfold lower
    linarith only [hz']

theorem cap (h : Bounds67 M B) (h₀ : Upper67 M B) : ClockStart M 78 := by
  have hm (j : ℕ) (hl : 67 ≤ j) (hj : j ≤ 144) : M j ≤ upper j ∧ M j ≤ 78 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases hl.eq_or_lt with he | hl
      · subst j
        exact ⟨h₀.1,h₀.1.trans (upper_row 66 (by decide)).2⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      have hb : B j ≤ 100 := by
        rcases lt_or_ge j 70 with he | he
        · exact h₀.2 j (by omega) he
        have hd := h.delay (j - 3) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hd
        exact hd.trans ((ih (j - 3) (by omega) (by omega) (by omega)).2.trans (by norm_num))
      have hs : Real.sqrt (B j) ≤ 10 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, hb.trans (by norm_num)⟩
      have he := mul_le_mul_of_nonneg_left hs (coeff_nonneg j)
      have hu := upper_row j (by omega)
      have ht : M (j + 1) ≤ upper (j + 1) := by
        linarith only [(ih j (by omega) (by omega) (by omega)).1,
          (le_abs_self _).trans (h.step j (by omega) (by omega)), he, hu.1]
      exact ⟨ht, ht.trans hu.2⟩
  exact ⟨by norm_num, (hm 144 (by decide) le_rfl).2,
    fun j hl hj => (hm j (by omega) hj.le).2.trans (by norm_num)⟩

theorem normalized (h : Bounds67 M B) (hs : Lower67 M) :
    ClockStart M (M 144 + ForecastSetup.extra M) := by
  have hx : 0 ≤ ForecastSetup.extra M := le_max_left _ _
  refine ⟨?_, le_add_of_nonneg_right hx, fun j hl hu => ?_⟩
  · exact sub_le_iff_le_add'.mp (le_max_right 0 (0.046 - M 144))
  exact ((h.start hs).2 j hl hu).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) (by norm_num))

end Bounds67
end Propagate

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
open ForecastSetup

section Step
variable {A : Finset BWord} {α : BWord → ℝ} {t j : ℕ}

open ForecastPower in
theorem total_step (hA : Seed A) (hα : Weighted A α) (ht : 1 ≤ t) (hs : 67 ≤ j) (hj : j < 256)
    (hp : Price j) :
    |total A α t (j + 1) - total A α t j| ≤ coeff j * √(B A α t j) + fixed j := by
  obtain ⟨E, b, he, hc, hr⟩ := hp
  rw [total_diff]
  have hd := deletion_loss hA hα ht (by omega) hj
  refine error_step (cur_le_next hj) (fun S _ x =>
    ⟨hist_nonneg hα hj.le t (nextQ j) S x, hist_cap hA hα ht hj le_rfl S x⟩)
    he (B_hist hA α t hj.le (nextQ j)) (M_hist hA α t hj) ?_ hc
    ((add_le_add_right hd _).trans hr)
  rw [sub_sub_cancel]

theorem bounds67 (hp : ForecastPower.Primitive) (hA : Seed A)
    (hα : Weighted A α) (hm : Decreasing A α) (ht : 1 ≤ t) :
    Bounds67 (total A α t) (B A α t) :=
  ⟨fun _ hs hj => delay_total hA hα hm t hs hj, fun i hs hi =>
    total_step hA hα ht hs (by omega) (ForecastPower.power_price hp hs hi)⟩

end Step

noncomputable def clockDeletion (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) : ℝ :=
  (∑ S ∈ window j, residueAvg (nextQ j) (fun x =>
    hist A α t j (nextQ j) S x * refDensity (nextQ j) x)) -
      (M A α t (j + 1) + drops A α t j)

structure ForecastLaws (A : Finset BWord) (α : BWord → ℝ) (t : ℕ) : Prop where
  seed : Seed A
  weighted : Weighted A α
  decreasing : Decreasing A α
  positive : 1 ≤ t
  early : Bounds67 (total A α t) (B A α t)
  band : ClockBandEstimate
  debit : ∀ j, 144 ≤ j → j < 253 → |clockDeletion A α t j| ≤ forecastF j

variable {A : Finset BWord} {α : BWord → ℝ} {t j K q : ℕ} {F : ℕ → ℝ}

namespace ForecastLaws

private theorem center_row (h : ForecastLaws A α t) (hu : j < 256) (S : ℕ)
    (hS : 1 - waitAvg (curQ j) clockCenter S ≤ 1 / 1000000000) :
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x * refDensity (curQ j) x) -
    residueAvg (curQ j) (fun x => hist A α t j (curQ j) S x *
      suffixLaw (curQ j) S clockCenter x) ≤ 1 / 1000000000 := by
  have hn : ∀ x, hist A α t j (curQ j) S x ≤ 1 := fun x =>
    (hist_cap h.seed h.weighted h.positive hu (cur_le_next hu) S x).trans
      (by norm_num)
  rw [← residueAvg_sub]
  refine le_trans ?_ ((suffixLaw_gap clockCenter_test (curQ j) S).trans_le
    hS)
  refine residueAvg_mono fun x => ?_
  rw [← mul_sub]
  exact mul_le_of_le_one_left (sub_nonneg.mpr (suffixLaw_le_ref clockCenter_test _ _ _)) (hn x)

private theorem center_at (h : ForecastLaws A α t) (hl : 30 ≤ j) (hu : j < 256)
    (hcard : (window j).card = 126868)
    (hclock : ∀ S ∈ window j, 1 - waitAvg (curQ j) clockCenter S ≤ 1 / 1000000000) :
    total A α t j ≤ clock A α t j clockCenter + 0.001 := by
  have he : M A α t j = ∑ S ∈ window j, residueAvg (curQ j) (fun x =>
      hist A α t j (curQ j) S x * refDensity (curQ j) x) := by
    rw [hist_pair_sum h.seed α t hu.le (curQ j)
      (fun _ => refDensity (curQ j))]
    simp only [M, look_zero hl, value_zero, continuation, mul_assoc]
  have hd := sum_le_sum (fun S hS => h.center_row hu S (hclock S hS))
  rw [sum_sub_distrib, ← he, ← mark_hist h.seed α t hu.le clockCenter,
    sum_const, nsmul_eq_mul] at hd
  rw [hcard] at hd
  unfold total clock
  linarith only [hd]

theorem center (h : ForecastLaws A α t) :
    total A α t 144 ≤ clock A α t 144 clockCenter + 0.001 := by
  have hcard : (window 144).card = 126868 := by
    rw [card_window (by decide), end_dates.2.2.1, end_dates.2.2.2.1]
  exact h.center_at (by decide : 30 ≤ 144) (by decide) hcard (fun _ hS => clockCenter_loss hS)

private theorem pairing (h : ForecastLaws A α t) (hl : 144 ≤ j) (hu : j < 253)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j) (hf : ForecastTest F)
    {δ : ℝ} (hδ : |δ| ≤ forecastF j) :
    |(∑ S ∈ window j, residueAvg q (fun x => hist A α t j q S x * suffixLaw q S F x)) - δ -
      (∑ S ∈ window j, residueAvg q (fun x =>
        hist A α t j q S x * proj (curQ j) (suffixLaw q S F) x))| ≤
      clockLoss j (B A α t j) := by
  refine clock_compare_abs h.band hl hu hq hqt (fun S _ x => ?_)
    (B_hist h.seed α t (by omega : j ≤ 256) q) hf hδ
  exact ⟨hist_nonneg h.weighted (by omega) _ _ _ _,
    hist_cap h.seed h.weighted h.positive (by omega) hqt S x⟩

noncomputable def delayed (A : Finset BWord) (α : BWord → ℝ) (t j : ℕ) : ℝ :=
  if 28 ≤ j then B A α t j else 0

theorem scalar (h : ForecastLaws A α t) :
    ClockScalar (total A α t) (delayed A α t) := by
  refine ⟨?_, fun i hl hu => ?_⟩
  · intro i hi
    rw [delayed]
    split
    · exact h.early.delay i (by omega) hi
    exact (M_nonneg h.weighted t (by omega : i ≤ 256)).trans
      (M_le_total h.decreasing t (by omega))
  rw [delayed, ite_eq_left (by omega)]
  have hi : i < 256 := by omega
  have hp := h.pairing hl hu (cur_le_next hi) le_rfl (F := fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) (h.debit i hl hu)
  have h₀ := M_hist h.seed α t hi
  rw [look_zero (by omega : 30 ≤ i)] at h₀
  simp only [law_zero] at h₀
  simp only [suffixLaw_one, clockDeletion] at hp
  rw [total_diff]
  linarith only [h₀, (abs_le.mp hp).2]

theorem cost (h : ForecastLaws A α t) {T : ℝ}
    (hs : ClockStart (total A α t) T) (hl : 144 ≤ j) (hu : j < 253) :
    clockLoss j (B A α t j) ≤ forecastClockCost j * T := by
  have he := h.scalar.cost hs hl hu
  rw [delayed, ite_eq_left (by omega)] at he
  exact he

theorem start (h : ForecastLaws A α t) (hs : Lower67 (total A α t)) :
    ClockStart (total A α t) (total A α t 144 + extra (total A α t)) :=
  h.early.normalized hs

theorem floor (h : ForecastLaws A α t) (hs : Lower67 (total A α t)) :
    0.031 ≤ total A α t 144 :=
  (h.early.start hs).1

private theorem full (h : ForecastLaws A α t)
    (hl : 144 ≤ j) (hu : j < 253) (hf : ForecastTest F) :
    clock A α t j (waitAvg (d (j + 4) - d (j + 3)) F) ≤
      clock A α t (j + 1) F + clockLoss j (B A α t j) := by
  have hj : j < 256 := by omega
  have hp := h.pairing hl hu (cur_le_next hj) le_rfl hf (h.debit j hl hu)
  have hn := clock_next_le h.seed h.weighted h.decreasing t (by omega : 30 ≤ j) hj hf
  have ht := clock_proj h.seed α t hj.le (cur_le_next hj) hf
  have h₁ : d j ≤ d (j + 3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j + 4) - d (j + 3) by unfold nextQ curQ; omega] at ht
  unfold clockDeletion at hp
  linarith only [ht, hn, (abs_le.mp hp).1]

theorem controls (h : ForecastLaws A α t)
    (hs : Lower67 (total A α t)) :
    ClockControl (total A α t) (credited (total A α t) (clock A α t)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [credited_start]
    exact h.center
  · intro F G hF hG hf
    rw [credited_start, credited_start]
    exact clock_scaled h.weighted (by decide) (booked_nonneg h.decreasing t (by decide))
      (by norm_num) hF hG hf
  · intro i hl hu F hf
    have ha := (h.full hl hu hf).trans (add_le_add le_rfl (h.cost (h.start hs) hl hu))
    unfold credited forecastClockCost
    unfold forecastClockCost at ha
    linarith only [ha]

end ForecastLaws

theorem forecast_terminal (h : ForecastLaws A α t)
    (hs : Lower67 (total A α t))
    (hl : 144 ≤ j) (hu : j < 253) (hk : d (j + 3) ≤ K) (hK : K ≤ d (j + 4)) :
    0.006 ≤ booked A α t j + ∑ u ∈ family A j,
      Active.scale * α u * rawTerm t u * suffixLaw (K - d j) u.length (clockWindow K)
        ((bsrc u t).num : ResidueGroup (K - d j)) := by
  have hj : j ≤ 256 := by omega
  have hq : curQ j ≤ K - d j := Nat.sub_le_sub_right hk _
  have hqt : K - d j ≤ nextQ j := Nat.sub_le_sub_right hK _
  have hp := h.pairing hl hu hq hqt (clockWindow_test K) (δ := 0)
    (by simpa using forecastF_nonneg j)
  have h₁ : d j ≤ d (j + 3) := d_le (by omega) (by omega)
  have ht := clock_proj h.seed α t hj hq (clockWindow_test K)
  rw [show K - d j - curQ j = K - d (j + 3) by unfold curQ; omega] at ht
  rw [hist_pair_sum h.seed α t hj (K - d j) (fun S => suffixLaw (K - d j) S (clockWindow K))]
    at hp
  refine ForecastSetup.partial_lower (h.controls hs) (h.floor hs) hl hu hk hK ?_
  linarith only [ht, (abs_le.mp hp).1, h.cost (h.start hs) hl hu]

theorem forecast_laws67 (hp : ForecastPower.Primitive) (hA : Seed A)
    (hα : Weighted A α) (hm : Decreasing A α) (ht : 1 ≤ t) :
    ForecastLaws A α t := by
  refine ⟨hA, hα, hm, ht, bounds67 hp hA hα hm ht, ?_, ?_⟩
  · intro l u q r W hl hu hr hw hh hd S F hF
    exact error_clock hl hu hr hw hh hd S hF
  · intro i hl hu
    have h := (deletion_loss hA hα ht (by omega : 25 ≤ i) (by omega : i < 256)).trans
      (endpointCost_le hl (by omega))
    simpa only [look_zero (by omega : 30 ≤ i), law_zero, clockDeletion] using h

theorem forecast_mid (hprof : ForecastPower.Primitive) (hA : Seed A) (ht : 1 ≤ t)
    (hl : ∀ β : BWord → ℝ, Weighted A β → Decreasing A β → (∀ u ∈ A, β u = 1) →
      Lower67 (total A β t)) : Terminal A (fun _ => 1) t := by
  intro β hw hm he i K hi hu hk hK
  exact (by norm_num : (0.0035 : ℝ) ≤ 0.006).trans
    (forecast_terminal (forecast_laws67 hprof hA hw hm ht) (hl β hw hm he) hi hu hk hK)

theorem forecast_late (hprof : ForecastPower.Primitive) {ξ : ℝ} (hA : SeedAt ξ A) (ht : 1 ≤ t)
    (hl : Lower67 (total A (fun _ => 1) t))
    (hu : Upper67 (total A (fun _ => 1) t) (B A (fun _ => 1) t)) :
    LateInput ξ t (family A 246) := by
  have h := forecast_laws67 hprof ⟨ξ,hA⟩ (one_weighted A)
    (inherited_decreasing (one_inherited A)) ht
  refine late_input hA (one_weighted A) (one_inherited A) ?_ ?_
  · intro i h₁ h₂
    have hb := (h.scalar.later (h.early.cap hu) (by omega : 144 ≤ i) (by omega)).1
    linarith only [hb, ClockGrid.spent_le (by omega : 144 ≤ i) (by omega)]
  exact (by norm_num : (0.004 : ℝ) ≤ 0.006).trans
    (ForecastSetup.restart (h.controls hl) (h.floor hl))

theorem forecast_apply67 (hprof : ForecastPower.Primitive)
    {A : Finset BWord} {ξ : ℝ} {t : ℕ}
    (hA : SeedAt ξ A) (ht : 1 ≤ t)
    (hl : ∀ β : BWord → ℝ, Weighted A β → Decreasing A β → (∀ u ∈ A, β u = 1) →
      Lower67 (total A β t))
    (hu : Upper67 (total A (fun _ => 1) t) (B A (fun _ => 1) t)) :
    Terminal A (fun _ => 1) t ∧ LateInput ξ t (family A 246) :=
  ⟨forecast_mid hprof ⟨ξ,hA⟩ ht hl, forecast_late hprof hA ht
    (hl _ (one_weighted A) (inherited_decreasing (one_inherited A)) (fun _ _ => rfl)) hu⟩

#print axioms Bounds67.scaled
#print axioms Bounds67.cap
#print axioms forecast_laws67
#print axioms forecast_terminal
#print axioms forecast_apply67

end CollatzLocal.Narrow.DensityRoute.Port.Restart
end
