module

public import ClockMark
import all HalfLedger

/-!
# Six extra centered comparisons

For generations 119 through 124 the first radius row of the existing
ledger still bounds all eight head bands. The six new coefficients and
their cumulative sums are checked against those same radii.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock.Early
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active Half
open Half.Ledger (valid valid_at cut bits radius high low fee priced overhead)

set_option maxRecDepth 8192

def coeff (j : ℕ) := ForecastLedger.read 0x00015cdcaee0000152987d370001b361733100018e7aaa6700022624f820000215cfcffa (j-119)

def cost (j : ℕ) := ForecastLedger.read 0x002cc9ce2b540026ca5b73ed0020f816820b00197bf9dc860012a23d1cb000092d2f7c59000000000000 (j-119)

theorem endpoints : cost 119 = 0 ∧ cost 125 ≤ 193000000000 := by decide +kernel

def pass (j : ℕ) : Bool :=
  Half.Ledger.row j 8 && decide (cut j 0 = curQ j ∧ cut j 8 = nextQ j ∧
    376 * Half.Ledger.clocks j * Half.Ledger.total j 8 ≤ 1000 * coeff j ^ 2 ∧
    376 * Half.Ledger.clocks j * 16 * 1000000000000 ≤ overhead j * (1000 * 2^44) ∧
    5 * cost j + 22 * coeff j + 80 * (ForecastLedger.f j + overhead j) ≤ 5 * cost (j+1))

set_option maxHeartbeats 1700000 in
theorem checked {j : ℕ} (hl : 119 ≤ j) (hu : j < 125) : pass j = true := by
  have h : ∀ i < 6, pass (i+119) = true := by decide +kernel
  simpa only [Nat.sub_add_cancel hl] using h (j-119) (by omega)

private theorem joined {j q : ℕ} (hp : ForecastPower.Primitive) (h : pass j = true)
    (hq : curQ j ≤ q) (S : ℕ) {F : ℕ → ℝ} (hf : ForecastTest F) {i : ℕ} (hi : i ≤ 8) :
    BandBound (curQ j) (min (cut j i) q) (suffixLaw q S F)
      (Half.Ledger.total j i / (1000000000000000000000000 : ℝ)) ((i : ℝ) * (2 * (2 / 2 ^ 44))) := by
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  induction i with
  | zero =>
    rw [h.2.1, min_eq_left hq, Half.Ledger.total, Nat.cast_zero, zero_div, zero_mul]
    exact BandBound.empty _ _
  | succ i ih =>
    have hv := valid_at h.1 hi
    simp only [valid, decide_eq_true_eq] at hv
    obtain ⟨h₀,h₁,_,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := hv
    have hb : BandBound (min (cut j i) q) (min (cut j (i+1)) q) (suffixLaw q S F)
        (Half.Ledger.fee j i / (1000000000000000000000000 : ℝ)) (2 * (2 / 2 ^ 44)) := by
      rcases le_total q (cut j i) with he | he
      · rw [min_eq_right he,min_eq_right (he.trans h₁.le)]
        exact (BandBound.empty _ _).mono (by positivity) (by positivity)
      rw [min_eq_left he]
      have hc : 317 * min (cut j (i+1)) q ≤ 200 * Half.Ledger.bits j i :=
        (Nat.mul_le_mul_left _ (min_le_left _ _)).trans h₄
      exact (Half.band hp (le_min h₁.le he) (min_le_right _ _) h₆ h₇ hc h₃ h₅ S hf).mono
        (priced h₈ h₉ h₁₀) le_rfl
    have whole := BandBound.join (le_min h₀ hq) (min_le_min h₁.le le_rfl) (ih (by omega)) hb
    refine whole.mono (le_of_eq ?_) (le_of_eq ?_)
    · rw [Half.Ledger.total, Nat.cast_add, add_div]
    · rw [Nat.cast_succ, add_mul, one_mul]

noncomputable def slope (j : ℕ) : ℝ := coeff j / (1000000000000 : ℝ)
noncomputable def charge (j : ℕ) : ℝ := cost j / (1000000000000 : ℝ)
noncomputable def fixed (j : ℕ) : ℝ := 0.376 * (window j).card * (16 / 2^44) + forecastF j

variable {j : ℕ}

theorem bands {q : ℕ} (hp : ForecastPower.Primitive) (hl : 119 ≤ j) (hu : j < 125)
    (hq : curQ j ≤ q) (hqt : q ≤ nextQ j) (S : ℕ) {F : ℕ → ℝ} (hf : ForecastTest F) :
    BandBound (curQ j) q (suffixLaw q S F)
      (Half.Ledger.total j 8 / (1000000000000000000000000 : ℝ)) (2 * (16 / 2 ^ 44)) := by
  have h := checked hl hu
  have he := joined hp h hq S hf (le_refl 8)
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.2.2.1,min_eq_right hqt] at he
  exact he.mono le_rfl (le_of_eq (by push_cast; ring))

set_option maxRecDepth 8192 in
theorem square (hl : 119 ≤ j) (hu : j < 125) :
    √(0.376 * (window j).card * (Half.Ledger.total j 8 / (1000000000000000000000000 : ℝ))) ≤ slope j := by
  have h := checked hl hu
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  have hc : (376 : ℝ) * Half.Ledger.clocks j * Half.Ledger.total j 8 ≤ 1000 * (coeff j : ℝ) ^ 2 :=
    by exact_mod_cast h.2.2.2.1
  rw [card_window (by omega), ← show Half.Ledger.clocks j = lo j + hi j + 1 by rfl, slope]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hc]⟩

theorem debit (hl : 119 ≤ j) (hu : j < 125) :
    charge j + 4.4 * slope j + 16 * fixed j ≤ charge (j+1) := by
  have h := checked hl hu
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at h
  have h₁ : (376 : ℝ) * Half.Ledger.clocks j * 16 * 1000000000000 ≤ overhead j * (1000*2^44 : ℝ) :=
    by exact_mod_cast h.2.2.2.2.1
  have h₂ : (5 : ℝ)*cost j + 22*coeff j + 80*((ForecastLedger.f j : ℝ) + overhead j) ≤
      5 * (cost (j+1) : ℝ) := by exact_mod_cast h.2.2.2.2.2
  rw [fixed,card_window (by omega), ← show Half.Ledger.clocks j = lo j + hi j + 1 by rfl]
  unfold charge slope forecastF
  linarith only [h₁,h₂]

#print axioms checked
#print axioms bands
#print axioms debit
end CollatzLocal.Narrow.Fourth.JointClock.Early
end
