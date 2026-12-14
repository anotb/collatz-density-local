module

public import Level.Count.Forecast.ForecastClockReach
public import Level.Count.Forecast.ForecastEarly

/-!
# The constant mark and the late comparison

The late stage can restart from the scalar controls through 144. The
upper estimate at the constant mark bounds subsequent raw masses.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset CollatzPosDens Five Active ClockGrid

noncomputable def clockLoss (j : ℕ) (b : ℝ) : ℝ :=
  coeff j * Real.sqrt b + fixed j

theorem clock_normalize {T b : ℝ} (hm : 0.046 ≤ T) (hr : b ≤ 1.2 * T)
    {j : ℕ} (hl : 144 ≤ j) (hu : j < 253) :
    clockLoss j b ≤ forecastClockCost j * T := by
  have hs : Real.sqrt b ≤ 6 * T := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith only [hm], hr.trans ?_⟩
    nlinarith only [hm]
  have hd : 6 * coeff j + 22 * fixed j ≤ forecastClockCost j := by
    unfold forecastClockCost
    linarith only [debit hl hu]
  have h₁ := mul_le_mul_of_nonneg_left hs (coeff_nonneg j)
  have h₂ := mul_le_mul_of_nonneg_left
    (by linarith only [hm] : 1 ≤ 22 * T) (fixed_nonneg j)
  have h₃ := mul_le_mul_of_nonneg_right hd (by linarith only [hm] : 0 ≤ T)
  unfold clockLoss
  linarith only [h₁, h₂, h₃]

/-- The later bound on total mass follows by using the constant test. -/
structure ClockScalar (M B : ℕ → ℝ) : Prop where
  delay : ∀ j < 254, B (j + 3) ≤ M j
  upper : ∀ j, 144 ≤ j → j < 253 → M (j + 1) - M j ≤ clockLoss j (B j)

namespace ClockScalar

variable {M B : ℕ → ℝ} {T : ℝ} {j : ℕ}

theorem later (h : ClockScalar M B) (hs : ClockStart M T) (hl : 144 ≤ j) (hu : j ≤ 253) :
    M j ≤ (1 + spent j) * T ∧ B j ≤ 1.2 * T := by
  have ht : 0 ≤ T := by linarith only [hs.floor]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    constructor
    · rcases hl.eq_or_lt with he | he
      · subst j
        simpa [spent, ClockGrid.start] using hs.anchor
      · have hp := ih (j - 1) (by omega) (by omega) (by omega)
        have hz := (h.upper (j - 1) (by omega) (by omega)).trans
          (clock_normalize hs.floor hp.2 (by omega) (by omega))
        unfold forecastClockCost at hz
        rw [Nat.sub_add_cancel (by omega)] at hz
        linarith only [hz, hp.1]
    · have hd := h.delay (j - 3) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hd
      rcases lt_or_ge (j - 3) 144 with he | he
      · exact hd.trans (hs.parents _ (by omega) he)
      · exact hd.trans ((ih (j - 3) (by omega) he (by omega)).1.trans
          (mul_le_mul_of_nonneg_right
            (by linarith only [spent_le he (by omega)] : 1 + spent (j - 3) ≤ 1.2) ht))

theorem cost (h : ClockScalar M B) (hs : ClockStart M T)
    (hl : 144 ≤ j) (hu : j < 253) : clockLoss j (B j) ≤ forecastClockCost j * T :=
  clock_normalize hs.floor (h.later hs hl hu.le).2 hl hu

theorem raw_cap (h : ClockScalar M B) (hs : ClockStart M 78)
    (hl : 144 ≤ j) (hu : j ≤ 253) : B j ≤ 100 :=
  (h.later hs hl hu).2.trans (by norm_num)

end ClockScalar

variable {j q : ℕ} {F : ℕ → ℝ}

/-- Price of a full or partial comparison. The term δ bounds the deleted
mass, with δ = 0 for a partial comparison. -/
theorem clock_compare_abs {b δ : ℝ} {A : ℕ → ResidueGroup q → ℝ}
    (hb : ClockBandEstimate) (hl : 144 ≤ j) (hu : j < 253)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j)
    (ha : ∀ i ∈ window j, ∀ x, 0 ≤ A i x ∧ A i x ≤ 0.376)
    (hm : b = ∑ i ∈ window j, residueAvg q (A i))
    (hf : ∀ i, 0 ≤ F i ∧ F i ≤ 1) (hd : |δ| ≤ forecastF j) :
    |(∑ i ∈ window j, residueAvg q (fun x => A i x * suffixLaw q i F x)) - δ -
      (∑ i ∈ window j, residueAvg q (fun x => A i x * proj (curQ j) (suffixLaw q i F) x))| ≤
        clockLoss j b := by
  exact error_step (δ := δ) (r := fixed j) (f' := fun i => suffixLaw q i F)
    (b := 32 * (1 / 2 ^ 48)) hq ha (fun i _ => clock_band_bound hb hl hu hq hqt i hf)
    hm rfl rfl (coeff_ge hl hu) (add_le_add le_rfl hd)

end CollatzLocal.Narrow
end

/-!
# Paying the clock cost with a smaller initial lower bound

Normalize the clock error to the larger of the actual starting mass and
.046. The excess over the starting mass is multiplied only by the spent
fraction. No part of that excess is included in the final mass.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Active ClockGrid

structure ForecastSetup (M B : ℕ → ℝ) : Prop where
  delay : ∀ j < 254, B (j + 3) ≤ M j
  start : 5.02 ≤ M 0 - forecastPenalty B → (∀ i < 3, 0 ≤ B i) →
    0.031 ≤ M 144 ∧ ∀ j, 141 ≤ j → j < 144 → M j ≤ 1.2 * M 144
  cap : M 0 ≤ 52 → (∀ i < 3, B i ≤ 100) → ClockStart M 78

theorem ForecastEarly.setup {M B : ℕ → ℝ} (h : ForecastEarly M B) : ForecastSetup M B := by
  refine ⟨h.delay, fun hs hb => ?_, h.cap⟩
  have hc := h.start hs hb
  exact ⟨(by norm_num : (0.031 : ℝ) ≤ 0.046).trans hc.floor, hc.parents⟩

namespace ForecastSetup

variable {M B : ℕ → ℝ} {L : ℕ → (ℕ → ℝ) → ℝ} {j K : ℕ}

noncomputable def extra (M : ℕ → ℝ) : ℝ := max 0 (0.046 - M 144)

theorem normalized (h : ForecastSetup M B) (hs : 5.02 ≤ M 0 - forecastPenalty B)
    (hb : ∀ i < 3, 0 ≤ B i) : ClockStart M (M 144 + extra M) := by
  have hx : 0 ≤ extra M := le_max_left _ _
  refine ⟨?_, le_add_of_nonneg_right hx, fun j hl hu => ?_⟩
  · exact sub_le_iff_le_add'.mp (le_max_right 0 (0.046 - M 144))
  exact ((h.start hs hb).2 j hl hu).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) (by norm_num))

noncomputable def credited (M : ℕ → ℝ) (L : ℕ → (ℕ → ℝ) → ℝ)
    (j : ℕ) (F : ℕ → ℝ) : ℝ := L j F + spent j * extra M

theorem credited_start (M : ℕ → ℝ) (L : ℕ → (ℕ → ℝ) → ℝ) (F : ℕ → ℝ) :
    credited M L 144 F = L 144 F := by
  simp only [credited, spent, ClockGrid.start, Nat.cast_zero, zero_div, zero_mul, add_zero]

private theorem net {r b : ℝ} (hm : 0.031 ≤ M 144) (hb : b ≤ 0.17)
    (hr : 0.49 * (M 144 - 0.001) ≤ r + b * (M 144 + extra M)) : 0.006 ≤ r := by
  have hn : 0 ≤ extra M := le_max_left _ _
  have hc := mul_le_mul_of_nonneg_right hb (by linarith only [hm, hn] : 0 ≤ M 144 + extra M)
  unfold extra at hr hc
  rcases le_total (0.046 - M 144) 0 with h | h
  · rw [max_eq_left h] at hr hc
    linarith only [hm, hr, hc]
  · rw [max_eq_right h] at hr hc
    linarith only [hm, hr, hc]

theorem restart (h : ClockControl M (credited M L)) (hs : 0.031 ≤ M 144) :
    0.006 ≤ L 246 (clockWindow 249848476) := by
  have he : d (246 + 3) = 249848476 := by decide +kernel
  have hp := h.price (by decide : 144 ≤ 246) (by decide) he.le (by decide)
  rw [he, Nat.sub_self, waitAvg_zero, credited] at hp
  exact net hs (spent_le (by decide : 144 ≤ 246) (by decide)) (by linarith only [hp])

theorem partial_lower (h : ClockControl M (credited M L)) (hs : 0.031 ≤ M 144)
    (hl : 144 ≤ j) (hu : j < 253) (hk : d (j + 3) ≤ K) (hK : K ≤ d (j + 4))
    {C : ℝ} (hc : L j (waitAvg (K - d (j + 3)) (clockWindow K)) ≤
      C + forecastClockCost j * (M 144 + extra M)) : 0.006 ≤ C := by
  have hmax : d 256 ≤ 400000000 := by decide +kernel
  have hk' := hK.trans ((d_le (i := j + 4) (by omega) (by decide : 256 ≤ 259)).trans hmax)
  have hp := h.price hl hu.le hk hk'
  unfold credited at hp
  unfold forecastClockCost at hc
  exact net hs (spent_le (j := j + 1) (by omega) hu) (by linarith only [hp, hc])

end ForecastSetup
end CollatzLocal.Narrow
end
