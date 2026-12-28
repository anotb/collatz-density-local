module

public import HalfData
public import HalfBand
public import Level.Five.GateNarrowForecastClockGrid
public import Level.Five.GateNarrowRelaxBounds

/-!
# Directed integer checks at the 128 centered forecast comparisons

Each retained energy is rounded up in units of 10⁻²⁴. A separate
square check recovers the coefficient after the clock histogram bound.
The cumulative cost also includes the omitted heads and old endpoint fees.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.Half.Ledger

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active

def width (j : ℕ) := (nextQ j - curQ j + 7) / 8
def cut (j i : ℕ) := min (nextQ j) (curQ j + i * width j)
def bits (j i : ℕ) := (317 * cut j (i+1) + 199) / 200
def high (j i : ℕ) := cut j i + 1 - winLo (bits j i) (radius j i)
def low (j i : ℕ) := cut j i - winHi (bits j i) (radius j i)

def fee (j i : ℕ) :=
  768000 * 1000000000000000000000000 *
    (high j i ^ 4 - low j i ^ 4) / (low j i ^ 4 * high j i ^ 4) + 1

def total (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total j i + fee j i

def valid (j i : ℕ) : Bool :=
  let m := cut j i
  let n := cut j (i+1)
  let H := bits j i
  let W := radius j i
  let p := 768000 * 1000000000000000000000000
  decide (curQ j ≤ m ∧ m < n ∧ n ≤ nextQ j ∧ 0 < H ∧ 317*n ≤ 200*H ∧
    16*H ≤ W^2 ∧ 1158 + winHi H W ≤ m ∧ winLo H W ≤ winHi H W ∧
    0 < low j i ∧ 0 < high j i ∧
    p * high j i ^ 4 ≤ fee j i * (low j i ^ 4 * high j i ^ 4) + p * low j i ^ 4)

def row (j : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => valid j i && row j i

def clocks (j : ℕ) := lo j + hi j + 1

def overhead (j : ℕ) := 376 * clocks j * 16 * 1000000000000 / (1000 * 2^44) + 1

def pass (j : ℕ) : Bool :=
  row j 8 && decide (cut j 0 = curQ j ∧ cut j 8 = nextQ j ∧
    376 * clocks j * total j 8 ≤ 1000 * coeff j ^ 2 ∧
    376 * clocks j * 16 * 1000000000000 ≤ overhead j * (1000 * 2^44) ∧
    5 * cost j + 22 * coeff j + 80 * (ForecastLedger.f j + overhead j) ≤ 5 * cost (j+1) ∧
    (144 ≤ j ∨ 5 * past j + 22 * ForecastPower.e j + 80 * ForecastLedger.f j ≤
      5 * past (j+1)))

def scan : ℕ → Bool
  | 0 => true
  | n+1 => pass (n+125) && scan n

private theorem valid_at {j i n : ℕ} (h : row j n = true) (hi : i < n) : valid j i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [row, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h'
    · exact h.1
    exact ih h.2 h'

private theorem pass_at {j n : ℕ} (h : scan n = true) (hl : 125 ≤ j) (hu : j < n + 125) :
    pass j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases eq_or_ne j (n + 125) with rfl | h'
    · exact h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem checked {j : ℕ} (hl : 125 ≤ j) (hu : j < 253) : pass j = true :=
  pass_at (n := 128) (by decide +kernel) hl hu

private theorem priced {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 768000 * 1000000000000000000000000 * b ^ 4 ≤
      p * (a ^ 4 * b ^ 4) + 768000 * 1000000000000000000000000 * a ^ 4) :
    30 * 160 ^ 2 * (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4) ≤
      p / (1000000000000000000000000 : ℝ) := by
  have h' : (768000 : ℝ) * 1000000000000000000000000 * (b : ℝ)^4 ≤
      p * ((a : ℝ)^4 * (b : ℝ)^4) +
      768000 * 1000000000000000000000000 * (a : ℝ)^4 := by exact_mod_cast h
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  field_simp
  linarith only [h']

private theorem joined {j q : ℕ} (hp : ForecastPower.Primitive) (h : pass j = true)
    (hq : curQ j ≤ q) (S : ℕ) {F : ℕ → ℝ} (hf : ForecastTest F) {i : ℕ} (hi : i ≤ 8) :
    BandBound (curQ j) (min (cut j i) q) (suffixLaw q S F)
      (total j i / (1000000000000000000000000 : ℝ)) ((i : ℝ) * (2 * (2 / 2 ^ 44))) := by
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  induction i with
  | zero =>
    rw [h.2.1, min_eq_left hq, total, Nat.cast_zero, zero_div, zero_mul]
    exact BandBound.empty _ _
  | succ i ih =>
    have hv := valid_at h.1 hi
    simp only [valid, decide_eq_true_eq] at hv
    obtain ⟨h₀,h₁,_,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hv
    have hb : BandBound (min (cut j i) q) (min (cut j (i+1)) q) (suffixLaw q S F)
        (fee j i / (1000000000000000000000000 : ℝ)) (2 * (2 / 2 ^ 44)) := by
      rcases le_total q (cut j i) with he | he
      · rw [min_eq_right he,min_eq_right (he.trans h₁.le)]
        exact (BandBound.empty _ _).mono (by positivity) (by positivity)
      rw [min_eq_left he]
      have hc : 317 * min (cut j (i+1)) q ≤ 200 * bits j i :=
        (Nat.mul_le_mul_left _ (min_le_left _ _)).trans h₄
      exact (band hp (le_min h₁.le he) (min_le_right _ _) h₆ h₇ hc h₃ h₅ S hf).mono
        (priced h₈ h₉ h₁₀) le_rfl
    have whole := BandBound.join (le_min h₀ hq) (min_le_min h₁.le le_rfl) (ih (by omega)) hb
    refine whole.mono (le_of_eq ?_) (le_of_eq ?_)
    · rw [total, Nat.cast_add, add_div]
    · rw [Nat.cast_succ, add_mul, one_mul]

noncomputable def slope (j : ℕ) : ℝ := coeff j / (1000000000000 : ℝ)
noncomputable def charge (j : ℕ) : ℝ := cost j / (1000000000000 : ℝ)
noncomputable def scalar (j : ℕ) : ℝ := past j / (1000000000000 : ℝ)
noncomputable def fixed (j : ℕ) : ℝ := 0.376 * (window j).card * (16 / 2^44) + forecastF j

variable {j : ℕ}

theorem bands {q : ℕ} (hp : ForecastPower.Primitive) (hl : 125 ≤ j) (hu : j < 253)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j) (S : ℕ) {F : ℕ → ℝ} (hf : ForecastTest F) :
    BandBound (curQ j) q (suffixLaw q S F)
      (total j 8 / (1000000000000000000000000 : ℝ)) (2 * (16 / 2 ^ 44)) := by
  have h := checked hl hu
  have he := joined hp h hq S hf (le_refl 8)
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.2.2.1,min_eq_right hqt] at he
  exact he.mono le_rfl (le_of_eq (by push_cast; ring))

set_option maxRecDepth 8192 in
theorem square (hl : 125 ≤ j) (hu : j < 253) :
    √(0.376 * (window j).card * (total j 8 / (1000000000000000000000000 : ℝ))) ≤ slope j := by
  have h := checked hl hu
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc : (376 : ℝ) * clocks j * total j 8 ≤ 1000 * (coeff j : ℝ) ^ 2 :=
    by exact_mod_cast h.2.2.2.1
  rw [card_window (by omega), ← show clocks j = lo j + hi j + 1 by rfl, slope]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hc]⟩

theorem debit (hl : 125 ≤ j) (hu : j < 253) :
    charge j + 4.4 * slope j + 16 * fixed j ≤ charge (j+1) := by
  have h := checked hl hu
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₁ : (376 : ℝ) * clocks j * 16 * 1000000000000 ≤ overhead j * (1000*2^44 : ℝ) :=
    by exact_mod_cast h.2.2.2.2.1
  have h₂ : (5 : ℝ)*cost j + 22*coeff j + 80*((ForecastLedger.f j : ℝ) + overhead j) ≤
      5 * (cost (j+1) : ℝ) := by exact_mod_cast h.2.2.2.2.2.1
  rw [fixed,card_window (by omega), ← show clocks j = lo j + hi j + 1 by rfl]
  unfold charge slope forecastF
  linarith only [h₁,h₂]

theorem scalar_debit (hl : 125 ≤ j) (hu : j < 144) :
    scalar j + 4.4 * ForecastPower.coeff j + 16 * forecastF j ≤ scalar (j+1) := by
  have h := checked hl (by omega : j < 253)
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₁ : (5 : ℝ)*past j + 22*ForecastPower.e j + 80*ForecastLedger.f j ≤
      5 * (past (j+1) : ℝ) := by exact_mod_cast h.2.2.2.2.2.2.resolve_left (not_le.mpr hu)
  unfold scalar ForecastPower.coeff forecastF
  linarith only [h₁]

#print axioms checked
#print axioms bands
#print axioms debit
#print axioms scalar_debit

end CollatzLocal.Narrow.Fourth.Half.Ledger
end

