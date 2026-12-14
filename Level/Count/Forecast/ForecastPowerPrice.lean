module

public import Level.Count.Forecast.ForecastExact
public import Level.Count.Comparison.ErrorPower

/-!
# The band estimates used after the first thirty generations

The intermediate estimates receive five percent more on their square-root
coefficient and twice the remaining allowance for discarded mass.
From generation 67 the ordinary fifth-power decay suffices.
-/

@[expose] public section
namespace CollatzLocal.Narrow.ForecastPower

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

def Primitive : Prop :=
  ∀ s : ℕ, 435 ≤ s → ∀ x : ResidueGroup s, IsUnit x →
    ‖refLawDft s x‖ ^ 2 ≤ 2.5 / (s : ℝ) ^ 5

def BandPrice (j : ℕ) : Prop :=
  ∃ E : ℝ, BandBound (curQ j) (nextQ j) (refDensity (nextQ j)) E
    (2 * (2 * (ForecastExact.b j / (100000000000000000000 : ℝ)))) ∧
    √(0.376 * (window j).card * E) ≤ 1.05 * forecastE j

namespace Small

def width (j : ℕ) := (nextQ j - curQ j + 9) / 10

def cut (j i : ℕ) := min (nextQ j) (curQ j + i * width j)

def bits (j i : ℕ) := (317 * cut j (i + 1) + 199) / 200

-- Twelve bits per radius, starting at band zero of generation 67.
set_option linter.style.longLine false in
def radius (j i : ℕ) := ((0x16816315E15915414E14914313E13816015C15715314E14914413F13A13515915515014B14614013B13613012B15214E14914514113C13813312E12A14B14714213E13913412F12A12511F14414013C13813312F12A12612111D13E13A13513112C12712211E11911313713413012C12712311F11B11711213212E12912512011C11711310E10912B12812412011C11811310F10B107 : ℕ) >>> (12 * (10 * (j - 67) + i))) % 4096

def low (j i : ℕ) := cut j i - winHi (bits j i) (radius j i)
def high (j i : ℕ) := cut j i + 1 - winLo (bits j i) (radius j i)

def price (j i : ℕ) :=
  50 * 1000000000000000000000000 * (high j i ^ 4 - low j i ^ 4) /
    (low j i ^ 4 * high j i ^ 4) + 1

def paid (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => paid j i + price j i

def valid (j i : ℕ) : Bool :=
  decide (curQ j ≤ cut j i ∧ cut j i < cut j (i + 1) ∧ cut j (i + 1) ≤ nextQ j ∧
    0 < bits j i ∧ 317 * cut j (i + 1) ≤ 200 * bits j i ∧ 7 * (29 + 1) * bits j i ≤ 20 * radius j i ^ 2 ∧
    435 + winHi (bits j i) (radius j i) ≤ cut j i ∧
    winLo (bits j i) (radius j i) ≤ winHi (bits j i) (radius j i) ∧
    0 < low j i ∧ 0 < high j i ∧
    50 * 1000000000000000000000000 * high j i ^ 4 ≤
      price j i * (low j i ^ 4 * high j i ^ 4) + 50 * 1000000000000000000000000 * low j i ^ 4)

def row (j : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => valid j i && row j i

def pass (j : ℕ) : Bool :=
  row j 10 && decide (cut j 0 = curQ j ∧ cut j 10 = nextQ j ∧
    20 * 100000000000000000000 ≤ ForecastExact.b j * 2 ^ 29)

def scan : ℕ → Bool
  | 0 => true
  | n + 1 => pass (n + 67) && scan n

private theorem valid_at {j i n : ℕ} (h : row j n = true) (hi : i < n) :
    valid j i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [row, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h'
    · exact h.1
    exact ih h.2 h'

private theorem pass_at {j n : ℕ} (h : scan n = true) (hl : 67 ≤ j) (hu : j < n + 67) :
    pass j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases eq_or_ne j (n + 67) with rfl | h'
    · exact h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- The kernel evaluates 100 bands, including the integer fourth powers.
theorem checked {j : ℕ} (hl : 67 ≤ j) (hu : j < 77) : pass j = true :=
  pass_at (n := 10) (by decide +kernel) hl hu

private theorem priced {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 50 * 1000000000000000000000000 * b ^ 4 ≤
      p * (a ^ 4 * b ^ 4) + 50 * 1000000000000000000000000 * a ^ 4) :
    (50 : ℝ) * (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4) ≤ p / (1000000000000000000000000 : ℝ) := by
  have h' : (50 : ℝ) * 1000000000000000000000000 * (b : ℝ) ^ 4 ≤
      (p : ℝ) * ((a : ℝ) ^ 4 * (b : ℝ) ^ 4) + (50 : ℝ) * 1000000000000000000000000 * (a : ℝ) ^ 4 :=
    by exact_mod_cast h
  field_simp
  linarith only [h']

private theorem joined {j : ℕ} (hp : Primitive)
    (h : pass j = true) {i : ℕ} (hi : i ≤ 10) :
    BandBound (curQ j) (cut j i) (refDensity (nextQ j))
      (paid j i / (1000000000000000000000000 : ℝ)) ((i : ℝ) * (2 * (2 / 2 ^ 29))) := by
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  induction i with
  | zero =>
    simpa only [h.2.1, paid, Nat.cast_zero, zero_div, zero_mul] using
      (BandBound.empty (curQ j) (refDensity (nextQ j)))
  | succ i ih =>
    have hv := valid_at h.1 hi
    rw [valid, decide_eq_true_eq] at hv
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,he⟩ := hv
    have localBound := error_power_small hp h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have whole := BandBound.join h₀ h₁.le (ih (by omega))
      (localBound.mono (priced h₈ h₉ he) le_rfl)
    refine whole.mono (le_of_eq ?_) (le_of_eq ?_)
    · rw [paid, Nat.cast_add, add_div]
    · rw [Nat.cast_succ, add_mul, one_mul]

theorem bounds (hp : Primitive) {j : ℕ} (hl : 67 ≤ j) (hu : j < 77) :
    BandBound (curQ j) (nextQ j) (refDensity (nextQ j))
      (paid j 10 / (1000000000000000000000000 : ℝ)) (2 * (20 / 2 ^ 29)) ∧
    0.376 * (window j).card * (20 / 2 ^ 29) + endpointCost j ≤ forecastF j := by
  have h := checked hl hu
  have he := joined hp h (le_refl 10)
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.2.2.1] at he
  refine ⟨he.mono le_rfl (by norm_num), ?_⟩
  refine le_trans ?_ (forecast_endpoint_early hu)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h.2.2.2

end Small
end CollatzLocal.Narrow.ForecastPower
end
