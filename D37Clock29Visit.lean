module

public import D37Clock29Wait
import all D37ForwardLedger
import all D37ForwardVisit
import all D37ClockLower
import all BookingIntegration
import all ClockFinish
import all ResetWait

/-! The same checked prices apply to the earlier lower edge. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Shorter

open Finset CollatzPosDens CollatzPosDens.Level.FixedTime Five Fourth
open Forward (x x_nonneg dates)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

section
open JointClock.Near (width avg_mono)
variable {R u b K D k : ℕ}

private theorem edge_shift (hk : D^2 ≤ 3*k+1) (hd : 0 < D) (t r : ℕ) :
    waitAvg (k+1) (edge K) (t+r) ≤ waitAvg (k+1) (edge K) t + (r:ℝ) / (2*D:ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hz := Smooth.add_atom (edge_test K) (edge_test K) hk hd (t+r+1) (t+r)
      (2*K - (t+r+1+15500)) (by
        intro i
        unfold edge Smooth.atom
        split_ifs <;> first | omega | norm_num)
    rw [← Nat.add_assoc,Nat.cast_succ,add_div]
    linarith only [hz,ih]

private theorem place {J : ℕ} (hb : K ≤ b + J) (hJ : 102753 ≤ J)
    (hr : R ≤ 2*u) (S : ℕ) :
    ∃ D : ℕ, width (waitAvg b (edge K)) u R S * (D:ℝ) ≤ R ∧
      3*(K-102753) ≤ (D+1)^2 + 2 + 3*(J-102753) := by
  cases b with
  | zero => exact ⟨0,by simp,by omega⟩
  | succ k =>
    let D := Nat.sqrt (3*k+1)
    have hl : D^2 ≤ 3*k+1 := by rw [sq]; exact Nat.sqrt_le _
    have hu : 3*k+1 < (D+1)^2 := Nat.lt_succ_sqrt' _
    refine ⟨D,?_,by omega⟩
    rcases Nat.eq_zero_or_pos D with h | h
    · simp [h]
    have hp : (0:ℝ) < D := by exact_mod_cast h
    have h' := edge_shift (K := K) hl h (S+(2*u-R)) (2*R)
    rw [show S+(2*u-R)+2*R = S+(2*u+R) by omega, Nat.cast_mul, Nat.cast_ofNat] at h'
    have h'' := (le_div_iff₀ (by positivity : 0 < 2*(D:ℝ))).mp (sub_le_iff_le_add'.mpr h')
    rw [width]
    linarith only [h'']

theorem edge_width {J t : ℕ} (hK : 102753 < K) (hb : K ≤ b + J) (hJ : 102753 ≤ J)
    (ht : (R+1)^2 + 2 + 3*(J-102753) ≤ 3*t^2) (u S : ℕ) (hr : R ≤ 2*u) :
    width (waitAvg b (edge K)) u R S ≤ t * x K := by
  let δ := width (waitAvg b (edge K)) u R S
  have hh := (edge_test K).avg b
  have hδ : 0 ≤ δ := sub_nonneg.mpr (avg_mono (edge_test K) (edge_mono K) b
    (by omega : S+(2*u-R) ≤ S+(2*u+R)))
  have h1 : δ ≤ 1 := (sub_le_self _ (hh _).1).trans (hh _).2
  obtain ⟨D,ha,hb'⟩ := place hb hJ hr S
  have ha' : δ*((D:ℝ)+1) ≤ (R:ℝ)+1 := by rw [mul_add,mul_one]; exact add_le_add ha h1
  have hd := pow_le_pow_left₀ (mul_nonneg hδ (add_nonneg (Nat.cast_nonneg D) zero_le_one)) ha' 2
  rw [mul_pow] at hd
  have hf : (3:ℝ)*((K-102753:ℕ):ℝ) ≤ ((D:ℝ)+1)^2 + 2 + 3*((J-102753:ℕ):ℝ) :=
    by exact_mod_cast hb'
  have hg : ((R:ℝ)+1)^2 + 2 + 3*((J-102753:ℕ):ℝ) ≤ 3*(t:ℝ)^2 := by exact_mod_cast ht
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ h1 2)
    (add_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (Nat.cast_nonneg (J-102753))))
  have hn : (0:ℝ) < ((K-102753:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  change δ ≤ (t:ℝ) * x K
  rw [x,← mul_div_assoc,mul_one,le_div_iff₀ (Real.sqrt_pos.2 hn)]
  apply le_of_sq_le_sq _ (Nat.cast_nonneg t)
  rw [mul_pow,Real.sq_sqrt hn.le]
  linarith only [hd,hg,he,mul_le_mul_of_nonneg_left hf (sq_nonneg δ)]



end

section
open Active hiding delay total
open JointClock.Near (avg_mono)
open Smooth.Ledger (cut)
open Forward (Safe Cover localCost band integrated)
open Forward.Ledger (total numA numB checked pass valid_at valid bits rad delay step root
    priced intercept tilt touch)

variable {j K : ℕ} {F : ℕ → ℝ}

private theorem joined (hp : ForecastPower.Primitive) (hl : 93 ≤ j) (hu : j < 155)
    (hK : 102753 < K) (hJ : 102753 ≤ d (j+4)) (hF : F = waitAvg (K-d (j+4)) (edge K))
    (hf : ForecastTest F) (hm : Monotone F) {i : ℕ} (hi : i ≤ 8) :
    ∃ E : ℕ → ℝ, (∀ S, BandBound (curQ j) (cut j i) (suffixLaw (nextQ j) S F)
      (E S) ((i : ℝ) * (2 * (2 / 2 ^ 44)))) ∧
      ∑ S ∈ window j, E S ≤ (total numA j i + total numB j i * x K) / (1000000000000000000000000 : ℝ) := by
  have hx := checked hl hu
  rw [pass, Bool.and_eq_true,decide_eq_true_eq] at hx
  induction i with
  | zero =>
    refine ⟨fun _ => 0,fun S => ?_,by simp [total]⟩
    simpa only [hx.2.1,Nat.cast_zero,zero_mul] using
      (BandBound.empty (curQ j) (suffixLaw (nextQ j) S F))
  | succ i ih =>
    obtain ⟨E,hE,hE'⟩ := ih (by omega)
    have he := valid_at hx.1 hi
    simp only [valid,decide_eq_true_eq] at he
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,g₁,g₂,g₃,g₄,g₅,f₁,f₂,f₃,f₄⟩ := he
    have hs : Safe (cut j i) (cut j (i+1)) (bits j i) (rad j i) (delay j i) :=
      ⟨h₁,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩
    have hc : Cover (cut j i) (bits j i) (rad j i) (step j i) := ⟨g₁,g₂,g₃,g₄,g₅⟩
    let z : ℝ := root j i * x K
    have hz : 0 ≤ z := mul_nonneg (Nat.cast_nonneg _) (x_nonneg _)
    have hw : ∀ u S, delay j i ≤ 2*u →
        JointClock.Near.width (waitAvg (nextQ j - cut j (i+1)) F) u (delay j i) S ≤ z := by
      rw [hF,← waitAvg_add (edge_test K)]
      exact edge_width hK (by omega : K ≤ (nextQ j - cut j (i+1) + (K - d (j+4))) + d (j+4))
        hJ f₁
    let C S := localCost z (cut j i) (cut j (i+1)) (bits j i) (rad j i) (delay j i) S
      (waitAvg (nextQ j - cut j (i+1)) F)
    refine ⟨fun S => E S + C S, fun S => ?_, ?_⟩
    · have whole := BandBound.join h₀ h₁.le (hE S) (band hp hs h₂ hf hm hz hw S)
      exact whole.mono le_rfl (le_of_eq (by rw [Nat.cast_succ, add_mul, one_mul]))
    rw [sum_add_distrib,total,total,Nat.cast_add,Nat.cast_add,add_mul,
      add_add_add_comm (total numA j i : ℝ),add_div]
    refine add_le_add hE' ?_
    have hi' := integrated hz hs hc (hf.avg (nextQ j - cut j (i+1))) (avg_mono hf hm _) (window j)
    rw [card_window (by omega), ← show Smooth.Ledger.clocks j = lo j + Active.hi j + 1 by rfl] at hi'
    exact hi'.trans (priced (T := step j i) (t := root j i) (R := delay j i) (c := Smooth.Ledger.clocks j)
      (x_nonneg K) f₂ f₃ f₄)


theorem bands (hp : ForecastPower.Primitive) (hl : 93 ≤ j) (hu : j < 155)
    (hK : 102753 < K) (hJ : 102753 ≤ d (j+4)) (hF : F = waitAvg (K-d (j+4)) (edge K))
    (hf : ForecastTest F) (hm : Monotone F) :
    ∃ E : ℕ → ℝ, (∀ S, BandBound (curQ j) (nextQ j) (suffixLaw (nextQ j) S F)
      (E S) (2 * (16 / 2 ^ 44))) ∧ √(0.376 * ∑ S ∈ window j, E S) ≤ Forward.Ledger.slope K j := by
  obtain ⟨E,hE,hE'⟩ := joined hp hl hu hK hJ hF hf hm (le_refl 8)
  have hx := checked hl hu
  rw [pass, Bool.and_eq_true, decide_eq_true_eq] at hx
  rw [hx.2.2.1] at hE
  refine ⟨E, fun S => (hE S).mono le_rfl (le_of_eq (by push_cast; ring)), ?_⟩
  have h₁ : (376:ℝ) * total numA j 8 + 1000 * (touch j : ℝ)^2 ≤
      2000 * intercept j * (touch j : ℝ) := by exact_mod_cast hx.2.2.2.1
  have h₂ : (376:ℝ) * total numB j 8 ≤ 2000 * tilt j * (touch j : ℝ) :=
    by exact_mod_cast hx.2.2.2.2
  have h₃ := x_nonneg K
  rw [Forward.Ledger.slope]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linarith only [hE',h₁,mul_le_mul_of_nonneg_right h₂ h₃,
    sq_nonneg ((intercept j:ℝ) + tilt j * x K - touch j)]


end

open Finset CollatzPosDens.Level.FixedTime Five Fourth Restart
open CollatzPosDens hiding scale
open Active hiding Seed family Weighted Decreasing Inherited B hist M drops booked total mark clock family_prefix
    family_shape family_head family_sum family_sum_add extendWeight_eq extendWeight_weighted
    extendWeight_inherited inherited_decreasing mem_family weight_tails family_offset one_weighted
    one_inherited B_nonneg M_nonneg drops_nonneg drops_zero booked_nonneg M_le_total total_of_inherited
    descendants_le delay delay_total through_date M_next total_diff hist_nonneg hist_pair hist_pair_sum
    B_hist row_spaced hist_cap M_hist M_next_hist mark_hist booked_zero reset_upper reset_central
    late_input clock_proj mark_as_branches mark_next_le mark_complement clock_next_le mark_window
    clock_scaled
open Fourth.JointClock.Near (error_sum avg_mono)
open Fourth.JointClock (Design finalMark final_test row)
open Forward (deletion parent initial_mass)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
attribute [local irreducible] Restart.family central Restart.total Restart.booked Restart.clock pending

variable {A : Finset BWord} {α β : BWord → ℝ} {j i t q K : ℕ} {F : ℕ → ℝ} {c : Design}


private theorem comparison (hp : ForecastPower.Primitive) (h : Restart.ForecastLaws A α t)
    (hl : 93 ≤ j) (hu : j < 155) (hK : 102753 < K)
    (hF : F = waitAvg (K-d (j+4)) (edge K)) (hf : ForecastTest F) (hm : Monotone F) :
    Restart.clock A α t j (waitAvg (d (j+4) - d (j+3)) F) ≤ Restart.clock A α t (j+1) F +
      (Forward.Ledger.slope K j * √(B A α t j) + Smooth.Ledger.fixed j) := by
  have hj : j < 256 := by omega
  have ha : ∀ i ∈ window j, ∀ x, 0 ≤ hist A α t j (nextQ j) i x ∧
      hist A α t j (nextQ j) i x ≤ 0.376 := fun i _ x =>
    ⟨hist_nonneg h.weighted hj.le _ _ i x, hist_cap h.seed h.weighted h.positive hj le_rfl i x⟩
  have hJ : 102753 ≤ d (j+4) := by rw [← dates.2.1]; exact d_le (by omega) (by omega)
  obtain ⟨E,he,hbound⟩ := bands hp hl hu hK hJ hF hf hm
  have hh := error_sum (E := E) (δ := Restart.clockDeletion A α t j) (r := Smooth.Ledger.fixed j)
    (f' := fun i => suffixLaw (nextQ j) i F) (b := 16 / 2 ^ 44)
    (cur_le_next hj) ha (fun i _ => he i)
    (B_hist h.seed α t hj.le (nextQ j)) rfl rfl hbound
    (add_le_add le_rfl (deletion h hl (by omega)))
  have hn := clock_next_le h.seed h.weighted h.decreasing t (by omega : 30 ≤ j) hj hf
  have ht := clock_proj h.seed α t hj.le (cur_le_next hj) hf
  have h₁ : d j ≤ d (j + 3) := d_le (by omega) (by omega)
  have h₂ := (grid hj).later
  rw [show nextQ j - curQ j = d (j + 4) - d (j + 3) by unfold nextQ curQ; omega] at ht
  unfold Restart.clockDeletion at hh
  linarith only [ht, hn, (abs_le.mp hh).1]

private theorem step (h : State A α t) (hl : 93 ≤ j) (hu : j < 155)
    (hK : 102753 < K)
    (hF : F = waitAvg (K-d (j+4)) (edge K)) (hf : ForecastTest F) (hm : Monotone F) :
    Restart.clock A α t j (waitAvg (d (j+4) - d (j+3)) F) ≤ Restart.clock A α t (j+1) F +
      (Forward.Rates.charge K (j+1) - Forward.Rates.charge K j) * total A α t 144 := by
  have hr := Forward.Rates.relative K hl hu h.floor (parent h hl hu)
  exact (comparison h.prim h.laws (by omega) hu hK hF hf hm).trans (add_le_add le_rfl hr)

private theorem compare (h : State A α t) (hl : 93 ≤ i) (hij : i ≤ j)
    (hu : j ≤ 155) (hk : d (j+3) ≤ K) (hK : 102753 < K) :
    Restart.clock A α t i (waitAvg (K - d (i+3)) (edge K)) ≤
      Restart.clock A α t j (waitAvg (K - d (j+3)) (edge K)) +
      (Forward.Rates.charge K j - Forward.Rates.charge K i) * total A α t 144 := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have ht := (grid (j := j) (by omega)).later
    rw [show j+1+3 = j+4 by omega] at hk ⊢
    have hp := ih (by omega) (ht.le.trans hk)
    rw [show K - d (j+3) = d (j+4) - d (j+3) + (K - d (j+4)) by omega,
      waitAvg_add (edge_test K)] at hp
    have hs := step h (by omega : 93 ≤ j) (by omega) hK rfl
      ((edge_test K).avg (K - d (j+4))) (avg_mono (edge_test K) (edge_mono K) _)
    linarith only [hp,hs]

theorem transport (h : State A α t) (hl : 129 ≤ j) (hu : j ≤ 155)
    (hk : d (j+3) ≤ K) (hK : 102753 < K) :
    Restart.clock A α t 93 (waitAvg (K - 102753) (edge K)) ≤
      Restart.clock A α t j (waitAvg (K - d (j+3)) (edge K)) +
      (0.290 + 286 * x K) * total A α t 144 := by
  have hs := compare h (le_refl 93) (by omega : 93 ≤ j) hu hk hK
  rw [dates.2.1] at hs
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Forward.Rates.early K hu) (by linarith only [h.floor])))

variable {S : ℕ}



private theorem wide_row {j : ℕ} (h : State A β t) (hj : j < 256)
    (hs : 1 - waitAvg (curQ j) initial S ≤ price (S-168832)) :
    residueAvg (curQ j) (fun x => hist A β t j (curQ j) S x * refDensity (curQ j) x) -
    residueAvg (curQ j) (fun x => hist A β t j (curQ j) S x *
      suffixLaw (curQ j) S initial x) ≤ 0.376 * price (S-168832) := by
  have hn : ∀ x, hist A β t j (curQ j) S x ≤ 0.376 :=
    hist_cap h.laws.seed h.laws.weighted h.laws.positive hj (cur_le_next hj) S
  rw [← residueAvg_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((suffixLaw_gap initial_test (curQ j) S).trans_le hs) (by norm_num : (0:ℝ)≤0.376))
  refine (residueAvg_mono (g := fun x => 0.376*(refDensity (curQ j) x -
    suffixLaw (curQ j) S initial x)) ?_).trans_eq ?_
  · intro x
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right (hn x)
      (sub_nonneg.mpr (suffixLaw_le_ref initial_test _ _ _))
  rw [residueAvg_def,residueAvg_def,← mul_sum,mul_left_comm]

private theorem broad_at {j : ℕ} (h : State A β t) (hj : j < 256) (hl : 30 ≤ j)
    (hp : (0.376:ℝ)*∑ S ∈ window j, price (S-168832) ≤ 0.00034)
    (hc' : ∀ S ∈ window j, 1 - waitAvg (curQ j) initial S ≤ price (S-168832)) :
    M A β t j ≤ Restart.mark A β t j initial + 0.00034 := by
  have he : M A β t j = ∑ S ∈ window j, residueAvg (curQ j) (fun x =>
      hist A β t j (curQ j) S x * refDensity (curQ j) x) := by
    rw [hist_pair_sum h.laws.seed β t hj.le (curQ j)
      (fun _ => refDensity (curQ j))]
    simp only [M,look_zero hl,value_zero,continuation,mul_assoc]
  have hd := sum_le_sum (fun S hS => wide_row h (S := S) hj (hc' S hS))
  rw [sum_sub_distrib,← he,← mark_hist h.laws.seed β t hj.le initial,← mul_sum] at hd
  linarith only [hd,hp]

theorem start (h : State A β t) :
    0.938 * total A β t 144 - 0.00034 ≤ Restart.clock A β t 93 initial := by
  have hc : M A β t 93 ≤ Restart.mark A β t 93 initial + 0.00034 :=
    broad_at h (by decide) (by decide) price_bound fun _ hs => initial_loss hs
  have ht : total A β t 93 ≤ Restart.clock A β t 93 initial + 0.00034 := by
    rw [total,Restart.clock]
    linarith only [hc]
  linarith only [ht,initial_mass h]

#print axioms bands
#print axioms start
#print axioms transport

variable {k : ℕ}
open Lower (cut cut_test outer_tail)

private theorem uniform_tail (hk : k ≤ K) (hK : K ≤ 400000000) (S : ℕ) :
    cut k (waitAvg (K-k) (edge K)) S ≤ waitAvg (K-k) (finalMark design K) S + 0.001 := by
  rw [cut]
  split
  · rename_i h
    let n := K-k
    have he : k+n = K := Nat.add_sub_of_le hk
    have hf := edge_test K
    have hg := final_test design K
    have hh := finishBy_test (2*n+120000)
    have hi (i : ℕ) : edge K (S+i) - finalMark design K (S+i) ≤
        1 - finishBy (2*n+120000) (0+i) := by
      have he' : 2 * (K+27440) = 2*k + 2*n + 54880 := by rw [← he]; ring
      simp only [edge,finalMark,design,clockWindow,finishBy,he']
      split_ifs <;> first | omega | norm_num
    refine sub_le_iff_le_add'.mp (le_trans ?_ (outer_tail n (by omega)))
    have hs' := Marked.geometric_total n
    change waitAvg n _ _ - waitAvg n _ _ ≤ _
    rw [waitAvg,waitAvg,waitAvg,← hs'.tsum_eq,
      ← (hf.summable n S).tsum_sub (hg.summable n S), ← hs'.summable.tsum_sub (hh.summable n 0)]
    refine ((hf.summable n S).sub (hg.summable n S)).tsum_le_tsum (fun w => ?_)
      (hs'.summable.sub (hh.summable n 0))
    simpa only [mul_sub,mul_one] using mul_le_mul_of_nonneg_left (hi w.val.valSum)
      (by positivity : 0 ≤ ((2:ℝ)^w.val.valSum)⁻¹)
  exact add_nonneg (((final_test design K).avg _ _).1) (by norm_num)

theorem clip (h : State A β t) (hl : 129 ≤ j) (hu : j ≤ 155)
    (hk : d (j+3) ≤ K) (hK : K ≤ 400000000) :
    Restart.clock A β t j (waitAvg (K - d (j+3)) (edge K)) ≤
    Restart.clock A β t j (waitAvg (K - d (j+3)) (finalMark design K)) +
      0.002 * total A β t 144 + 0.00002 := by
  have hf := (edge_test K).avg (K - d (j+3))
  have hg := (final_test design K).avg (K - d (j+3))
  have h₁ := Lower.trim_loss h hl hu hf
  have h₂ := Lower.uniform h hl hu (cut_test _ hf) hg (uniform_tail hk hK)
  linarith only [h₁,h₂,Lower.mass_bound h hl hu]

#print axioms uniform_tail
#print axioms clip


set_option exponentiation.threshold 390000

variable {N : ℕ} {ξ : ℝ}

theorem positive (h : State A β t) (hl : 144 ≤ j) (hu : j < 253)
    (hk : d (j+3) ≤ K) (hK : K ≤ d (j+4)) :
    0.00465 ≤ booked A β t j + pending design A β t j K := by
  let i := min j 155
  have il : 129 ≤ i := by unfold i; omega
  have iu : i ≤ 155 := min_le_right _ _
  have hi : i ≤ j := min_le_left _ _
  have hbase := (d_le (by omega : i+3 ≤ j+3) (by omega)).trans hk
  have hmin : 943393 ≤ K := by
    have ht := (d_le (by omega : 144+3 ≤ j+3) (by omega)).trans hk
    rwa [show d (144+3) = 943393 by decide +kernel] at ht
  have hmax : K ≤ 400000000 := hK.trans ((d_le (by omega : j+4 ≤ 256) (by decide)).trans
    (Mid.final_date.trans_le (by decide)))
  have hs := transport h il iu hbase (by omega)
  have hz := clock_scaled h.laws.weighted (by decide : 93 ≤ 256)
    (booked_nonneg h.laws.decreasing t (by decide)) (gain_le hmin)
    initial_test ((edge_test K).avg (K - 102753)) (gain hmin)
  have hb := clip h il iu hbase hmax
  have hm : 0 ≤ total A β t 144 := by linarith only [h.floor]
  have ht := (State.LaterPart.transport (c := design) h il hi hu hk hK).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Lower.Rates.later (by omega : 129 ≤ j) hu) hm))
  have hx := x_nonneg K
  have hg := mul_le_mul_of_nonneg_left (start h)
    (by linarith only [hx] : 0 ≤ 1 / 2 + 308 * x K)
  linarith only [hs,hz,hb,ht,hg,h.floor,gain_le hmin,mul_nonneg hx hm]

open Fourth.Book (stopped level_low level_high)

theorem both (hp : ForecastPower.Primitive) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^376958*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Visit 15499 120 N t ∧ Heads 15499 N t := by
  have hA : Seed A := ⟨ξ,ha⟩
  let α := fun _ : BWord => (1 : ℝ)
  have hα : ∀ u ∈ A, 0 ≤ α u ∧ α u ≤ 1 := fun _ _ => ⟨zero_le_one,le_rfl⟩
  have h₁ := level_low ht hn
  have h₂ := level_high ht ((Nat.mul_pos (Nat.two_pow_pos _) ht).trans_le hn) hu.le
  push_cast at h₁ h₂
  have hc : (15499 : ℝ) = design.E := by norm_num [design]
  obtain ⟨j,hj,a⟩ := JointClock.date_exists (c := design) (N := N) (t := t)
    (by linarith only [h₁]) (by linarith only [h₂]) (by decide : 144 ≤ 252)
    (by rw [show d (144+3) = 943393 by decide +kernel]; push_cast; linarith only [h₁,hc])
  refine date_visit a (by omega) (by linarith only [h₂]) hA ha hxi hα ht
    ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 1200 ≤ 376958))).trans hn) ?_
  have hw := stopped_weighted hA hα N t
  have hm := stopped_decreasing hA hα N t
  have hs := stopped_seed hA (by linarith only [h₁] : 14607 ≤ crossingLevel N t) α
  exact positive ⟨hp,forecast_laws67 hp hA hw hm ht,h _ hw hm hs⟩ hj a.index a.low a.high

theorem visit (hp : ForecastPower.Primitive) (ha : SeedAt ξ A) (hxi : ξ ≤ 3/4)
    (ht : 1 ≤ t) (hn : 2^376958*t ≤ N) (hu : N < 2^150000000*t)
    (h : Entry A t) : Visit 15499 120 N t := (both hp ha hxi ht hn hu h).1

#print axioms positive
#print axioms both
#print axioms visit

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Shorter
end