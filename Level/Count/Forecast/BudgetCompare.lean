module

public import Level.Count.Forecast.BudgetPhase
public import Level.Count.Forecast.BudgetPower
public import Level.Count.Lift.Lift
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The entropy inequalities required from the inverse blocks

Entropy is measured in units of 1/65536 bit. We reserve one hundredth
of a bit for the end of the noise interval and another hundredth for
all block errors in each phase. The trajectory of the preliminary long
blocks must be common to the different options.
-/

@[expose] public section
namespace CollatzLocal.Narrow

open Finset

noncomputable def scaledLoss (n k : ℕ) : ℝ :=
  65536 * (Real.log (3 ^ (n - 1)) - Real.log k) / Real.log 2

theorem scaledLoss_iff {n k x : ℕ} (hk : 0 < k) :
    (x : ℝ) ≤ scaledLoss n k ↔
      k ^ 65536 * 2 ^ x ≤ (3 ^ (n - 1)) ^ 65536 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlog := Real.log_le_log_iff
    (show 0 < (k : ℝ) ^ 65536 * 2 ^ x by positivity)
    (show 0 < ((3 : ℝ) ^ (n - 1)) ^ 65536 by positivity)
  rw [← Nat.cast_le (α := ℝ)]
  push_cast
  rw [← hlog, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow 2, Real.log_pow, scaledLoss, le_div_iff₀ h₂]
  norm_num only [Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

/-- Count of complete active blocks in the option that starts with i long blocks. -/
def fullBlocks (b p i : ℕ) : ℕ := b - i - 1 - (if i < p then 1 else 0)

/-- Precision when the phase begins, after long blocks and a possible short block. -/
def phaseStart (n p i : ℕ) : ℕ := n - 13 * (i + if i < p then 1 else 0)

/-- Legality of one phase at new precision n and total additional cost T. -/
def OptionOK (n b p T i D s t : ℕ) : Prop :=
  let m := fullBlocks b p i
  i ≤ p ∧ 183 ≤ D ∧ D ≤ 648 ∧ 0 < s ∧ 0 < t ∧ 1 ≤ m ∧ m < 100 ∧
    317 * (phaseStart n p i - 1) ≤ 200 * (m * D + 238) ∧
    278 * i + (if i < p then 123 else 0) + 63 + D * (m + 1) ≤ T

instance (n b p T i D s t : ℕ) : Decidable (OptionOK n b p T i D s t) := by
  simp only [OptionOK]
  infer_instance

/-- All choices of phase have the same remaining precision and can be padded to T. -/
theorem option_duration {n b p T i D s t : ℕ} (h : OptionOK n b p T i D s t)
    {j : ℕ} (hj : j < D) :
    278 * i + (if i < p then 123 else 0) +
      (64 + j + fullBlocks b p i * D + (if j < 91 then D - 1 - j else 0)) ≤ T := by
  obtain ⟨_, hD, _, _, _, _, _, _, ht⟩ := h
  have h' := phase_duration (m := fullBlocks b p i) hD hj
  omega

/-- Increment sum and one bound for each choice of phase. -/
def PhaseIncrements (x m D s t : ℕ) (q a : ℝ) : Prop :=
  ∃ E : ℕ → ℝ, (∀ z ∈ Ico 91 (m * D + 182), 0 ≤ E z) ∧
    q - a - 65536 / 100 ≤ (∑ z ∈ Ico 91 (m * D + 182), E z) ∧
    ∀ j ∈ range D,
      (t : ℝ) * (∑ z ∈ Ico 91 (m * D + 182), if j ∈ activePhases m D z then E z else 0)
        ≤ (s + (t : ℝ)) * (q - x + 65536 / 100)

def phaseNum (D t : ℕ) : ℕ := (D - 91) * t

def phaseDen (D s t : ℕ) : ℕ := D * (s + t)

theorem phaseNum_lt {D s : ℕ} (hD : 183 ≤ D) (hs : 0 < s) (t : ℕ) :
    phaseNum D t < phaseDen D s t := by
  unfold phaseNum phaseDen
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le D 91))
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

theorem PhaseIncrements.total {x m D s t : ℕ} {q a : ℝ}
    (h : PhaseIncrements x m D s t q a) (hD : 183 ≤ D) (hs : 0 < s) :
    50 * (phaseNum D t : ℝ) * (q - a) ≤ (phaseDen D s t : ℝ) * (50 * (q - x) + 65536) := by
  obtain ⟨E, he, hstart, hphase⟩ := h
  have h₁ := mul_le_mul_of_nonneg_left hstart (Nat.cast_nonneg (α := ℝ) (D - 91))
  have h₂ := mul_le_mul_of_nonneg_left
    (h₁.trans (phase_average hD E he)) (Nat.cast_nonneg (α := ℝ) t)
  have h₃ := sum_le_sum hphase
  rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at h₃
  have h₄ : (phaseNum D t : ℝ) ≤ phaseDen D s t := by exact_mod_cast (phaseNum_lt hD hs t).le
  unfold phaseNum phaseDen at h₄ ⊢
  simp only [Nat.cast_mul, Nat.cast_add] at h₄ ⊢
  linarith only [h₂.trans h₃, h₄]

/-- The h-values represent cumulative deficit reduction along one trajectory.
q is the deficit at the start of the phase, a the initial noise charge. -/
def Trajectory (n b p T x : ℕ) (δ : ℝ) (h : ℕ → ℝ) : Prop :=
  h 0 = 0 ∧ ∀ i D s t, OptionOK n b p T i D s t → CubeGain (D - 91) 8 s t →
    ∃ q a : ℝ, q ≤ δ - h i ∧
      (i = p → a ≤ 155 * 65536) ∧
      (i < p → 143 * a ≤ 1790 * (h (i + 1) - h i)) ∧
      PhaseIncrements x (fullBlocks b p i) D s t q a

/-- The preliminary move can change its offset between binary branches.
This real-polygon form is independent of the representation of those moves. -/
def LongPolygon : Prop :=
  ∀ {x : ℝ}, 1 ≤ x → x ≤ 2 ^ 155 →
    (x / 2 ^ 155) ^ ((36 : ℝ) / (36 + 143)) ≤
      FourRoute.Harper.curve 155 40 x / 2 ^ 155

theorem long_polygon : LongPolygon := by
  intro x hx hx'
  exact checked_polygon (s := 36) (t := 143) (by decide +kernel) hx hx'

/-- The remaining physical entropy statement for 13-letter inverse blocks.
All numerical estimates on binary neighborhoods are supplied separately. -/
def SweepLaw (G : Finset ℕ) : Prop :=
  LongPolygon → 1430 * (36 + 143) ≤ 1790 * 143 →
  ∀ R C x b p T y, 0 < R → p + 2 ≤ b → 2400 + R + 13 * b ≤ 12000 →
    Deficit G 2400 R C x → (y = 1 ∨ y = 2) → 0 < bad G 2400 (R + 13 * b) (C + T) y →
    ∃ h : ℕ → ℝ, Trajectory (2400 + R + 13 * b) b p T x
      (scaledLoss (2400 + R + 13 * b) (bad G 2400 (R + 13 * b) (C + T) y)) h

end CollatzLocal.Narrow
end
