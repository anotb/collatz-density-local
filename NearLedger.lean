module

public import NearBand
import all ResetLedger

/-!
# Fees for the monotone clock comparison

Use the head-count and wait radii of the smoothed ledger. Here an
energy charge already includes every starting time. Round each band
up by less than 10⁻²⁴ and take the square root only once per stage.
The two packed columns from near_grid.py are checked below.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Fourth.JointClock.Near.Ledger

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Active
open Smooth.Ledger (cut bits radius delay high low fixed)
set_option maxRecDepth 8192

set_option linter.style.longLine false in
def coeff (j : ℕ) := ForecastLedger.read 0x2d62f07100002c12022a0000375a3a76000032f83ae40000443b1988000042466f03000053083a4d00004c869fe3000066185089000063324ba200007bf4a8280000725695fe000097fbf842000093bd04010000b81a37810000a9f322b20000e123f2ae0000dae148f900010feb91240000fb3f90b000014ba77eb90001427e45e000018f52c6b40001715b71d30001e5be096b0001d83a5bcc0002477397c300021bdf76e1 (j-101)

set_option linter.style.longLine false in
def cost (j : ℕ) := ForecastLedger.read 0x681aceffe60067529c46b1006690366d9e00659c2f84d30064bb73b41100638ec7f42d00626ab8da630060fcf19596005fabcd0405005dea2a4513005c35497570005a137a8fa000581bfe922800557ee06be50052f471c680004fca0474c8004cddde0f220048fee360f700453b74e5cf00408ea77b0a003c3ccf8670003689308c780030fde0a801002a2084f84f0023c70373eb001b6d6b03da00134f487202000947c4bf4e000000000000 (j-101)

def fee (j i : ℕ) :=
  30 * (4 * Smooth.Ledger.clocks j + 52480 * delay j i) * 1000000000000000000000000 *
    (high j i ^ 4 - low j i ^ 4) / (low j i ^ 4 * high j i ^ 4) + 1

def total (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => total j i + fee j i

def valid (j i : ℕ) : Bool :=
  let p := 30 * (4 * Smooth.Ledger.clocks j + 52480 * delay j i) * 1000000000000000000000000
  decide (p * high j i ^ 4 ≤ fee j i * (low j i ^ 4 * high j i ^ 4) + p * low j i ^ 4)

def row (j : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => valid j i && row j i

def pass (j : ℕ) : Bool :=
  row j 8 && decide (376 * total j 8 ≤ 1000 * coeff j ^ 2 ∧
    5 * cost j + 22 * coeff j + 80 * (ForecastLedger.f j + Smooth.Ledger.overhead j) ≤ 5 * cost (j+1))

def scan : ℕ → Bool
  | 0 => true
  | n+1 => pass (n+101) && scan n

private theorem valid_at {j i n : ℕ} (h : row j n = true) (hi : i < n) : valid j i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [row, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h'
    · exact h.1
    exact ih h.2 h'

private theorem pass_at {j n : ℕ} (h : scan n = true) (hl : 101 ≤ j) (hu : j < n + 101) :
    pass j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    rcases eq_or_ne j (n + 101) with rfl | h'
    · exact h.1
    exact ih h.2 (by omega)

set_option maxHeartbeats 7000000 in
theorem checked {j : ℕ} (hl : 101 ≤ j) (hu : j < 129) : pass j = true :=
  pass_at (n := 28) (by decide +kernel) hl hu

private theorem priced {a b p R c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : 30 * (4*c + 52480 * R) * 1000000000000000000000000 * b ^ 4 ≤
      p * (a ^ 4 * b ^ 4) + 30 * (4*c + 52480 * R) * 1000000000000000000000000 * a ^ 4) :
    30 * priceSum c R * (1 / (a : ℝ) ^ 4 - 1 / (b : ℝ) ^ 4) ≤
      p / (1000000000000000000000000 : ℝ) := by
  have h' : (30 : ℝ) * (4*c + 52480 * R) * 1000000000000000000000000 * (b : ℝ)^4 ≤
      p * ((a : ℝ)^4 * (b : ℝ)^4) +
      30 * (4*c + 52480 * R) * 1000000000000000000000000 * (a : ℝ)^4 := by exact_mod_cast h
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [priceSum]
  field_simp
  linarith only [h']

variable {j : ℕ} {F : ℕ → ℝ}

private theorem joined (hp : ForecastPower.Primitive) (hl : 101 ≤ j) (hu : j < 129)
    (hf : ForecastTest F) (hm : Monotone F) {i : ℕ} (hi : i ≤ 8) :
    ∃ E : ℕ → ℝ, (∀ S, BandBound (curQ j) (cut j i) (suffixLaw (nextQ j) S F)
      (E S) ((i : ℝ) * (2 * (2 / 2 ^ 44)))) ∧
      ∑ S ∈ window j, E S ≤ total j i / (1000000000000000000000000 : ℝ) := by
  have h := Smooth.Ledger.checked hl (by omega : j < 185)
  rw [Smooth.Ledger.pass, Bool.and_eq_true, decide_eq_true_eq] at h
  have hx := checked hl hu
  rw [pass, Bool.and_eq_true] at hx
  induction i with
  | zero =>
    refine ⟨fun _ => 0,fun S => ?_,by simp [total]⟩
    simpa only [h.2.1,Nat.cast_zero,zero_mul] using
      (BandBound.empty (curQ j) (suffixLaw (nextQ j) S F))
  | succ i ih =>
    obtain ⟨E,hE,hE'⟩ := ih (by omega)
    have hv := Smooth.Ledger.valid_at h.1 hi
    simp only [Smooth.Ledger.valid, decide_eq_true_eq] at hv
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,_⟩ := hv
    have hs : Smooth.Safe (cut j i) (cut j (i+1)) (bits j i) (radius j i) (delay j i) :=
      ⟨h₁,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩
    let C S := localCost (cut j i) (cut j (i+1)) (bits j i) (radius j i) (delay j i) S
      (waitAvg (nextQ j - cut j (i+1)) F)
    refine ⟨fun S => E S + C S, fun S => ?_, ?_⟩
    · have whole := BandBound.join h₀ h₁.le (hE S) (band hp hs h₂ hf hm S)
      exact whole.mono le_rfl (le_of_eq (by rw [Nat.cast_succ, add_mul, one_mul]))
    rw [sum_add_distrib,total,Nat.cast_add,add_div]
    refine add_le_add hE' ?_
    have hi' := integrated hs (hf.avg (nextQ j - cut j (i+1))) (avg_mono hf hm _) (window j)
    rw [card_window (by omega), ← show Smooth.Ledger.clocks j = lo j + Active.hi j + 1 by rfl] at hi'
    have he := valid_at hx.1 hi
    simp only [valid,decide_eq_true_eq] at he
    exact hi'.trans (priced h₁₂ h₁₃ he)

noncomputable def slope (j : ℕ) : ℝ := coeff j / (1000000000000 : ℝ)
noncomputable def charge (j : ℕ) : ℝ := cost j / (1000000000000 : ℝ)

theorem bands (hp : ForecastPower.Primitive) (hl : 101 ≤ j) (hu : j < 129)
    (hf : ForecastTest F) (hm : Monotone F) :
    ∃ E : ℕ → ℝ, (∀ S, BandBound (curQ j) (nextQ j) (suffixLaw (nextQ j) S F)
      (E S) (2 * (16 / 2 ^ 44))) ∧ √(0.376 * ∑ S ∈ window j, E S) ≤ slope j := by
  obtain ⟨E,hE,hE'⟩ := joined hp hl hu hf hm (le_refl 8)
  have h := Smooth.Ledger.checked hl (by omega : j < 185)
  rw [Smooth.Ledger.pass, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.2.2.1] at hE
  refine ⟨E, fun S => (hE S).mono le_rfl (le_of_eq (by push_cast; ring)), ?_⟩
  have hx := checked hl hu
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at hx
  have hc : (376 : ℝ) * total j 8 ≤ 1000 * (coeff j : ℝ) ^ 2 :=
    by exact_mod_cast hx.2.1
  rw [slope]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hc,hE']⟩

theorem debit (hl : 101 ≤ j) (hu : j < 129) :
    charge j + 4.4 * slope j + 16 * fixed j ≤ charge (j+1) := by
  have h := Smooth.Ledger.checked hl (by omega : j < 185)
  rw [Smooth.Ledger.pass, Bool.and_eq_true, decide_eq_true_eq] at h
  have hx := checked hl hu
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at hx
  have h₁ : (376 : ℝ) * Smooth.Ledger.clocks j * 16 * 1000000000000 ≤ Smooth.Ledger.overhead j * (1000*2^44 : ℝ) :=
    by exact_mod_cast h.2.2.2.2.2.1
  have h₂ : (5 : ℝ)*cost j + 22*coeff j + 80*((ForecastLedger.f j : ℝ) + Smooth.Ledger.overhead j) ≤
      5 * (cost (j+1) : ℝ) := by exact_mod_cast hx.2.2
  rw [fixed,card_window (by omega), ← show Smooth.Ledger.clocks j = lo j + Active.hi j + 1 by rfl]
  unfold charge slope forecastF
  linarith only [h₁,h₂]

theorem endpoints : cost 101 = 0 ∧ cost 129 ≤ 448000000000 := by decide +kernel

#print axioms checked
#print axioms bands
#print axioms debit
#print axioms endpoints

end CollatzLocal.Narrow.Fourth.JointClock.Near.Ledger
end
