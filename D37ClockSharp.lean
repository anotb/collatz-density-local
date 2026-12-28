module

public import NearVisit
import all HalfInitial
import all ResetLedger
import all Level.Five.GateNarrowForecastClockLaw

/-! Carry the increasing mark to the earlier of the terminal observation
    and date 142. Only the remaining comparisons use the general test. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Sharp

open Finset CollatzPosDens.Level.FixedTime Five Fourth Active
open CollatzPosDens hiding scale
open Fourth.JointClock (Design finalMark final_test)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Ledger
open Fourth.JointClock.Near (priceSum localCost band integrated avg_mono)
open Smooth.Ledger (cut bits radius delay high low fixed)

set_option linter.style.longLine false in
def coeff (j : ℕ) := ForecastLedger.read 0x9986b6200000d000b4900000c9d143800000ff4b37e00000ea82747000013cd99dc00001337aea2000018421f530000164c899b00001e0a854a00001d293bd2000024b9266b000021c9bb2600002d62f07100002c12022a0000375a3a76000032f83ae40000443b1988000042466f03000053083a4d00004c869fe3000066185089000063324ba200007bf4a8280000725695fe000097fbf842000093bd04010000b81a37810000a9f322b20000e123f2ae0000dae148f900010feb91240000fb3f90b000014ba77eb90001427e45e000018f52c6b40001715b71d30001e5be096b0001d83a5bcc0002477397c300021bdf76e1 (j-101)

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
  row j 8 && decide (376 * total j 8 ≤ 1000 * coeff j ^ 2)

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

set_option maxHeartbeats 10000000 in
theorem checked {j : ℕ} (hl : 101 ≤ j) (hu : j < 142) : pass j = true :=
  pass_at (n := 41) (by decide +kernel) hl hu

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

private theorem joined (hp : ForecastPower.Primitive) (hl : 101 ≤ j) (hu : j < 142)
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

theorem bands (hp : ForecastPower.Primitive) (hl : 101 ≤ j) (hu : j < 142)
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
    by exact_mod_cast hx.2
  rw [slope]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hc,hE']⟩

#print axioms checked
#print axioms bands
end Ledger

namespace Rates

def factor (j : ℕ) : ℕ := if j < 144 then 570 else 740
def excess (j : ℕ) := 376 * (lo j + hi j + 1) * 16 * 1000000000000 / (1000*2^44) + 1

def step (p : ℕ → ℕ) (j : ℕ) := factor j * p j + 3200 * (ForecastLedger.f j + excess j)
def cumulative (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => if j < 103 then 0 else cumulative p j + step p j

noncomputable def charge (p : ℕ → ℕ) (j : ℕ) := cumulative p j / (100000000000000 : ℝ)

theorem costs : cumulative Ledger.coeff 142 ≤ 50000000000000 ∧
    cumulative Half.Ledger.coeff 253 ≤ cumulative Half.Ledger.coeff 142 + 6200000000000 ∧
    ∀ j < 142, 129 ≤ j → step Half.Ledger.coeff j ≤ 6200000000000 := by decide +kernel

theorem scales : 31800000000 ≤ ForecastPower.y 144 ∧
    (∀ i < 144, 100 ≤ i → 125 * ForecastPower.y i ≤ 129 * ForecastPower.y 144) ∧
    Smooth.Ledger.past 144 ≤ Smooth.Ledger.past 103 + 19000000000 := by decide +kernel

theorem increasing (p : ℕ → ℕ) : Monotone (charge p) := by
  apply monotone_nat_of_le_succ
  intro j
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)
  rw [cumulative]
  split
  · rename_i hj
    cases j with
    | zero => simp [cumulative]
    | succ j => rw [cumulative,ite_eq_left (by omega)]
  exact Nat.le_add_right _ _

theorem early {j : ℕ} (hu : j ≤ 142) :
    charge Ledger.coeff j - charge Ledger.coeff 103 ≤ 0.500 := by
  have h : (cumulative Ledger.coeff 142 : ℝ) ≤ 50000000000000 := by exact_mod_cast costs.1
  have h' := increasing Ledger.coeff hu
  unfold charge at h' ⊢
  rw [show cumulative Ledger.coeff 103 = 0 by decide +kernel,Nat.cast_zero]
  linarith only [h,h']

theorem later {j : ℕ} (hl : 129 ≤ j) (hu : j < 253) :
    charge Half.Ledger.coeff (j+1) - charge Half.Ledger.coeff (min j 142) ≤ 0.062 := by
  rcases lt_or_ge j 142 with hj | hj
  · have h : (step Half.Ledger.coeff j : ℝ) ≤ 6200000000000 := by
      exact_mod_cast costs.2.2 j hj hl
    rw [min_eq_left hj.le,charge,charge,cumulative,ite_eq_right (by omega),Nat.cast_add]
    linarith only [h]
  rw [min_eq_right hj]
  have h : (cumulative Half.Ledger.coeff 253 : ℝ) ≤
      cumulative Half.Ledger.coeff 142 + 6200000000000 := by exact_mod_cast costs.2.1
  have h' := increasing Half.Ledger.coeff (show j+1 ≤ 253 by omega)
  unfold charge at h' ⊢
  linarith only [h,h']

variable {j : ℕ} {m b : ℝ}

theorem debit (p : ℕ → ℕ) (hl : 103 ≤ j) (hu : j < 253) :
    factor j / (100 : ℝ) * (p j / (1000000000000 : ℝ)) + 32 * Half.Ledger.fixed j ≤
    charge p (j+1) - charge p j := by
  have h₀ : 376 * (lo j + hi j + 1) * 16 * 1000000000000 ≤ excess j * (1000*2^44) := by
    rw [excess]
    omega
  have he : (376 : ℝ) * ((lo j : ℝ) + hi j + 1) * 16 * 1000000000000 ≤
      excess j * (1000*2^44 : ℝ) := by exact_mod_cast h₀
  rw [charge,charge,cumulative,ite_eq_right (by omega),step,Half.Ledger.fixed,
    card_window (by omega),forecastF]
  push_cast
  linarith only [he]

theorem relative (p : ℕ → ℕ) (hl : 103 ≤ j) (hu : j < 253) (hm : 0.0318 ≤ m)
    (hb : √b ≤ factor j / (100:ℝ) * m) :
    (p j / (1000000000000 : ℝ)) * √b + Half.Ledger.fixed j ≤
      (charge p (j+1) - charge p j) * m := by
  have he : 0 ≤ p j / (1000000000000 : ℝ) := by positivity
  have hf : 0 ≤ Half.Ledger.fixed j := add_nonneg (by positivity) (forecastF_nonneg _)
  have h₀ := mul_le_mul_of_nonneg_right (debit p hl hu) (by linarith only [hm] : 0 ≤ m)
  have h₁ := mul_le_mul_of_nonneg_left hb he
  have h₂ := mul_le_mul_of_nonneg_right (by linarith only [hm] : 1 ≤ 32*m) hf
  linarith only [h₀,h₁,h₂]

#print axioms costs
#print axioms scales
#print axioms later
#print axioms relative

end Rates

variable {j S k K : ℕ}

def design : Design := ⟨23399,23490,by decide,by decide,by decide⟩

noncomputable def initial (S : ℕ) : ℝ :=
  if 2*152365 ≤ S + 20050 ∧ S ≤ 2*152365 + 48000 then 1 else 0

theorem initial_test : ForecastTest initial := by
  intro S
  unfold initial
  split <;> norm_num

theorem dates : d 103 = 134917 ∧ d (103+3) = 152365 ∧ curQ 103 = 17448 :=
  by decide +kernel

theorem wide_loss (hs : S ∈ window 103) :
    1 - waitAvg (curQ 103) initial S ≤ 1 / 10^10 := by
  rw [dates.2.2]
  rw [mem_window,dates.1, show lo 103 = 18728 by decide +kernel,
    show hi 103 = 21361 by decide +kernel] at hs
  have hi := waitAvg_interval (t := S) (L := 33573) (R := 44896)
    initial_test 17448 (fun i h₁ h₂ => by rw [initial,ite_eq_left (by omega)])
  have hl := (waitAvg_too_early (n := 17448) (L := 33573) (x := 661)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 26 (by norm_num))
  have hr := (waitAvg_too_late (n := 17448) (L := 44896) (x := 5000)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 26 (by norm_num))
  linarith only [hi,hl,hr]


noncomputable def lower (K S : ℕ) : ℝ := if 2*K ≤ S+23400 then 1 else 0
noncomputable def trimmed (K S : ℕ) : ℝ :=
  if 2*K ≤ S+23400 ∧ S ≤ 2*K+76000 then 1 else 0

theorem lower_test (K : ℕ) : ForecastTest (lower K) := by
  intro n
  unfold lower
  split <;> norm_num

theorem lower_mono (K : ℕ) : Monotone (lower K) := by
  intro x y h
  unfold lower
  split_ifs <;> first | omega | norm_num

theorem trim_test (K : ℕ) : ForecastTest (trimmed K) := by
  intro n
  unfold trimmed
  split <;> norm_num

private theorem late_tail (n : ℕ) (hn : n ≤ 324740) :
    1 - waitAvg n (finishBy (2*n+10000)) 0 ≤ 1 / 10^10 := by
  have hu : (n : ℝ) ≤ 324740 := by exact_mod_cast hn
  refine (waitAvg_too_late (x := 5000) (by omega) (by norm_num)
    (by push_cast; linarith)).trans ((exp_le_pow 26 ?_).trans (by norm_num))
  rw [div_le_iff₀ (by positivity)]
  push_cast
  linarith only [hu]

private theorem outer_tail (n : ℕ) (hn : n ≤ 702377) :
    1 - waitAvg n (finishBy (2*n+15000)) 0 ≤ 1 / 10^10 := by
  have hu : (n : ℝ) ≤ 702377 := by exact_mod_cast hn
  refine (waitAvg_too_late (x := 7500) (by omega) (by norm_num)
    (by push_cast; linarith)).trans ((exp_le_pow 26 ?_).trans (by norm_num))
  rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < 2*n+15000))]
  push_cast
  linarith only [hu]

theorem gain (hl : 465529 ≤ K) (hu : K ≤ 854742) (S : ℕ) :
    0.974 * initial S ≤ waitAvg (K-152365) (lower K) S := by
  rw [initial]
  split
  · rename_i ht
    let n := K-152365
    have hn : 313164 ≤ n := by unfold n; omega
    have hN : n ≤ 702377 := by unfold n; omega
    have he : 152365+n = K := Nat.add_sub_of_le (by omega)
    have hi := waitAvg_interval (t := S) (L := 2*n-3351) (R := 2*n+15000)
      (lower_test K) n (fun i h₁ _ => by rw [lower,ite_eq_left (by omega)])
    have hp : 1 ≤ 2*n-3351 := by omega
    have hu' : (n:ℝ) ≤ 702377 := by exact_mod_cast hN
    have ha := (waitAvg_too_early (n := n) (L := 2*n-3351) (x := 1675) hp (by norm_num)
      (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)).trans
      (exp_le_pow 4 (by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hp), Nat.cast_sub (by omega)]
        push_cast
        linarith only [hu']))
    change 0.974 * 1 ≤ waitAvg n (lower K) S
    linarith only [hi,ha,outer_tail n hN]
  rw [mul_zero]
  exact ((lower_test K).avg _ _).1

theorem data (hl : 129 ≤ j) (hu : j ≤ 142) :
    465529 ≤ d (j+3) ∧ d (j+3) ≤ 854742 ∧ curQ j ≤ 324740 ∧
      hi j ≤ 66000 ∧ lo j + hi j + 1 ≤ 130000 := by
  interval_cases j <;> decide +kernel

theorem gap (hl : 129 ≤ j) (hu : j ≤ 142) (hs : S ∈ window j) :
    waitAvg (curQ j) (lower (d (j+3))) S - waitAvg (curQ j) (trimmed (d (j+3))) S ≤
      1 / 10^10 := by
  let n := curQ j
  have ht := (data hl hu).2.2
  rw [mem_window] at hs
  have he : d j + n = d (j+3) := Nat.add_sub_of_le (d_le (by omega) (by omega))
  have hf := lower_test (d (j+3))
  have hg := trim_test (d (j+3))
  have hh := finishBy_test (2*n+10000)
  have h (i : ℕ) : lower (d (j+3)) (S+i) - trimmed (d (j+3)) (S+i) ≤
      1 - finishBy (2*n+10000) (0+i) := by
    unfold lower trimmed finishBy
    split_ifs <;> first | omega | norm_num
  refine le_trans ?_ (late_tail n ht.1)
  have hs' := Marked.geometric_total n
  change waitAvg n _ _ - waitAvg n _ _ ≤ _
  rw [waitAvg,waitAvg,waitAvg,← hs'.tsum_eq,
    ← (hf.summable n S).tsum_sub (hg.summable n S), ← hs'.summable.tsum_sub (hh.summable n 0)]
  refine ((hf.summable n S).sub (hg.summable n S)).tsum_le_tsum (fun w => ?_)
    (hs'.summable.sub (hh.summable n 0))
  simpa only [mul_sub,mul_one] using mul_le_mul_of_nonneg_left (h w.val.valSum)
    (by positivity : 0 ≤ ((2:ℝ)^w.val.valSum)⁻¹)


private theorem included {k n i S : ℕ} (he : k + n = K)
    (ht : 2 * k ≤ S + 23400 ∧ S ≤ 2 * k + 76000)
    (hi : 2*n-1 < i) (hu : i ≤ 2*n + 130000) :
    finalMark design K (S+i) = 1 := by
  have he' : 2 * (K+23490) = 2*k + 2*n + 46980 := by rw [← he]; ring
  simp only [finalMark, design, clockWindow, he']
  rw [ite_eq_left (by omega)]

theorem median (hl : k ≤ K) (hu : K ≤ 400000000) (S : ℕ) :
    0.499 * trimmed k S ≤ waitAvg (K-k) (finalMark design K) S := by
  rw [trimmed]
  split
  · rename_i ht
    have hl' := hl
    rcases hl.eq_or_lt with rfl | hk
    · rw [Nat.sub_self,waitAvg_zero]
      change (0.499 : ℝ) * 1 ≤ clockWindow (k + 23490) S
      rw [clockWindow,ite_eq_left (by omega)]
      norm_num
    let n := K-k
    have hn : 0 < n := by unfold n; omega
    have he : k + n = K := Nat.add_sub_of_le hl'
    have hm := seed_half (h := n) (S := 2*n-1) (by omega)
    rw [← waitAvg_complement] at hm
    have hi := waitAvg_interval (t := S) (L := 2*n-1) (R := 2*n+130000)
      (final_test design K) n (fun _ hi hu => included he ht hi hu)
    have hr := Half.tail n (by unfold n;omega)
    change 0.499 * 1 ≤ waitAvg n (finalMark design K) S
    linarith only [hm,hi,hr]
  rw [mul_zero]
  exact ((final_test design K).avg _ _).1


#print axioms wide_loss
#print axioms gain
#print axioms gap
#print axioms median

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Sharp
end