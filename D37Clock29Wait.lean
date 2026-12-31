module

public import D37ForwardVisit
import all D37ForwardWait
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Two thresholds in the date 93 clock. Only the shortest parent row is
charged its full lower-tail bound. Higher rows have geometrically decaying
bills and a miss of the first threshold is only a six-percent loss. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Shorter

open Finset CollatzPosDens.Level.FixedTime Five Fourth
open Active (d lo hi window curQ mem_window)
open JointClock (Design finalMark final_test)
open Forward (x x_nonneg dates)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {k n K S i : ℕ}

def design : Design := ⟨15499,27440,by decide,by decide,by decide⟩

noncomputable def initial (S : ℕ) : ℝ :=
  if 191354 ≤ S then 1 else if 191104 ≤ S then 0.94 else 0

noncomputable def edge (K S : ℕ) : ℝ := if 2*K ≤ S+15500 then 1 else 0

theorem initial_test : ForecastTest initial := by
  intro S
  unfold initial
  split_ifs <;> norm_num

theorem edge_test (K : ℕ) : ForecastTest (edge K) := by
  intro n
  unfold edge
  split <;> norm_num

theorem edge_mono (K : ℕ) : Monotone (edge K) := by
  intro a b h
  unfold edge
  split_ifs <;> first | omega | norm_num


private theorem high (hn : 840640 ≤ n) :
    1/2 + 308 * (1 / √(n:ℝ)) ≤ 1 - waitAvg n (finishBy (2*n-1349)) 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := seed_half (h := k+1) (S := 2*k+1) (by omega)
  rw [← waitAvg_complement] at h
  have ha := Forward.accumulate (by omega : 840639 ≤ k) (by decide : 1348 ≤ 1378)
  rw [show 2*(k+1)-1349 = 2*k+1-1348 by omega]
  norm_num only [Nat.cast_ofNat] at ha
  have hc := Forward.center (by omega : 12 ≤ k)
  rw [div_eq_mul_inv] at hc
  rw [one_div (√((k.succ:ℕ):ℝ))]
  linarith only [h,ha,hc,Forward.p_nonneg k 0]


private theorem low (hn : 840640 ≤ n) :
    1/2 + 269 * (1 / √(n:ℝ)) ≤ 1 - waitAvg n (finishBy (2*n-1099)) 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := seed_half (h := k+1) (S := 2*k+1) (by omega)
  rw [← waitAvg_complement] at h
  have ha := Forward.accumulate (by omega : 840639 ≤ k) (by decide : 1098 ≤ 1378)
  rw [show 2*(k+1)-1099 = 2*k+1-1098 by omega]
  norm_num only [Nat.cast_ofNat] at ha
  have hc := Forward.center (by omega : 12 ≤ k)
  rw [div_eq_mul_inv] at hc
  rw [one_div (√((k.succ:ℕ):ℝ))]
  linarith only [h,ha,hc,Forward.p_nonneg k 0]


theorem gain_le (hK : 943393 ≤ K) : 1/2 + 308*x K ≤ 1 := by
  linarith only [Forward.gain_le hK,x_nonneg K]

private theorem start_mark (hK : 943393 ≤ K) {a : ℕ} (ha : a ≤ 1348)
    (hS : 2*102753 + a ≤ S+15500) :
    1 - waitAvg (K-102753) (finishBy (2*(K-102753)-(a+1))) 0 ≤
      waitAvg (K-102753) (edge K) S := by
  let n := K-102753
  let L := 2*n-(a+1)
  have h₀ := Marked.geometric_total n
  change 1 - waitAvg n (finishBy L) 0 ≤ waitAvg n (edge K) S
  rw [waitAvg,waitAvg,← h₀.tsum_eq, ← h₀.summable.tsum_sub ((finishBy_test L).summable n 0)]
  refine (h₀.summable.sub ((finishBy_test L).summable n 0)).tsum_le_tsum (fun w => ?_)
    ((edge_test K).summable n S)
  have he : 1 - finishBy L (0+w.val.valSum) ≤ edge K (S+w.val.valSum) := by
    unfold finishBy edge L n
    split_ifs <;> first | omega | norm_num
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ ((2:ℝ)^w.val.valSum)⁻¹)]

theorem gain (hK : 943393 ≤ K) (S : ℕ) :
    (1/2 + 308*x K) * initial S ≤ waitAvg (K-102753) (edge K) S := by
  have hn : 840640 ≤ K-102753 := by omega
  rw [initial]
  split
  · rw [mul_one]
    exact (high hn).trans (start_mark hK (le_refl 1348) (by omega))
  split
  · have h := (low hn).trans (start_mark (S := S) hK (by decide : 1098 ≤ 1348) (by omega))
    change 1/2 + 269*x K ≤ _ at h
    have h₀ : (916:ℝ) ≤ √((K-102753:ℕ):ℝ) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast (by omega : 916^2 ≤ K-102753)
    have hx : x K ≤ 1/916 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<916) h₀
    linarith only [h,hx]
  rw [mul_zero]
  exact ((edge_test K).avg _ _).1

private theorem geo_exp (a i : ℕ) :
    Real.exp (-((a:ℝ) + (i:ℝ)/40)) ≤ (1/(2.7:ℝ)^a)*(40/41:ℝ)^i := by
  have h₁ : 2.7 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h₂ : (41:ℝ)/40 ≤ Real.exp (1/40) := by
    linarith only [Real.add_one_le_exp (1/40)]
  rw [Real.exp_neg,Real.exp_add,show (i:ℝ)/40=(i:ℝ)*(1/40) by ring,
    Real.exp_nat_mul,show (a:ℝ) = (a:ℝ)*1 by ring,Real.exp_nat_mul,mul_inv,← one_div,
    ← inv_pow,← one_div]
  refine mul_le_mul (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by norm_num) h₁ a)) ?_ (by positivity) (by positivity)
  exact pow_le_pow_left₀ (by positivity) ((one_div_le_one_div_of_le (by norm_num) h₂).trans
    (by norm_num)) i

private theorem early {L a : ℕ} (hp : 0 < L) (hu : L ≤ 22521)
    (hc : 2*L*(40*a+i) ≤ 40*(23131-L)^2) :
    waitAvg 11566 (finishBy L) 0 ≤ (1/(2.7:ℝ)^a)*(40/41:ℝ)^i := by
  have he : 2*(L:ℝ)*(40*a+i) ≤ 40*(23131-(L:ℝ))^2 := by
    have h : 2*(L:ℝ)*(40*a+i) ≤ 40*(((23131-L:ℕ):ℝ))^2 := by exact_mod_cast hc
    rwa [Nat.cast_sub (by omega),Nat.cast_ofNat] at h
  have hl : (L:ℝ) ≤ 22521 := by exact_mod_cast hu
  have hx : 0 ≤ (23131-(L:ℝ))/2 := by linarith only [hl]
  refine (waitAvg_too_early hp hx (by push_cast; linarith only)).trans
    ((Real.exp_le_exp.mpr ?_).trans (geo_exp a i))
  rw [div_le_iff₀ (Nat.cast_pos.mpr hp)]
  linarith only [he]

noncomputable def price (i : ℕ) : ℝ :=
  (0.06/(2.7:ℝ)^8 + 1/(2.7:ℝ)^16)*(40/41:ℝ)^i

theorem initial_loss (hs : S ∈ window 93) :
    1 - waitAvg (curQ 93) initial S ≤ price (S-168832) := by
  rw [dates.2.2]
  rw [mem_window,dates.1, show lo 93 = 13542 by decide +kernel,
    show hi 93 = 15779 by decide +kernel] at hs
  let i := S-168832
  have hi : i ≤ 30000 := by unfold i; omega
  let A := max 1 (22521-i)
  let B := max 1 (22271-i)
  have h₁ : waitAvg 11566 (finishBy A) 0 ≤ (1/(2.7:ℝ)^8)*(40/41:ℝ)^i := by
    apply early (by unfold A;omega) (by unfold A;omega)
    by_cases h : i < 22521
    · rw [show A = 22521-i by unfold A;omega,show 23131-(22521-i)=610+i by omega]
      have h' := Nat.mul_le_mul_right (40*8+i) (by omega : 2*(22521-i) ≤ 2*22521)
      nlinarith only [h']
    rw [show A = 1 by unfold A;omega]
    omega
  have h₂ : waitAvg 11566 (finishBy B) 0 ≤ (1/(2.7:ℝ)^16)*(40/41:ℝ)^i := by
    apply early (by unfold B;omega) (by unfold B;omega)
    by_cases h : i < 22271
    · rw [show B = 22271-i by unfold B;omega,show 23131-(22271-i)=860+i by omega]
      have h' := Nat.mul_le_mul_right (40*16+i) (by omega : 2*(22271-i) ≤ 2*22271)
      nlinarith only [h']
    rw [show B = 1 by unfold B;omega]
    omega
  refine le_trans ?_ (show (0.06:ℝ) * waitAvg 11566 (finishBy A) 0 +
      waitAvg 11566 (finishBy B) 0 ≤ price i from by unfold price; linarith only [h₁,h₂])
  have h₀ := Marked.geometric_total 11566
  have ha := (finishBy_test A).summable 11566 0
  have hb := (finishBy_test B).summable 11566 0
  have f : ∀ u, 1-initial (S+u) ≤ 0.06*finishBy A (0+u)+finishBy B (0+u) := by
    intro u
    unfold initial finishBy A B i
    split_ifs <;> first | omega | norm_num
  rw [waitAvg,waitAvg,waitAvg,← h₀.tsum_eq,← h₀.summable.tsum_sub (initial_test.summable _ _),
    ← tsum_mul_left,← (ha.mul_left (0.06:ℝ)).tsum_add hb]
  refine (h₀.summable.sub (initial_test.summable _ _)).tsum_le_tsum (fun w => ?_)
    ((ha.mul_left _).add hb)
  linarith only [mul_le_mul_of_nonneg_left (f w.val.valSum)
    (by positivity : (0:ℝ) ≤ ((2:ℝ)^w.val.valSum)⁻¹)]

theorem price_bound : (0.376:ℝ) * ∑ S ∈ window 93, price (S-168832) ≤ 0.00034 := by
  let A := (window 93).image (fun i => i-168832)
  have hi : Set.InjOn (fun i : ℕ => i-168832) (window 93) := by
    intro a ha b hb h
    have he : ∀ x ∈ window 93, 168832 ≤ x := by
      intro x hx
      rw [mem_window,dates.1, show lo 93 = 13542 by decide +kernel] at hx
      omega
    have := he a ha
    have := he b hb
    change a-168832=b-168832 at h
    omega
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 40/41)
    (by norm_num : (40:ℝ)/41 < 1)
  have hu : (∑ i ∈ A, (40/41:ℝ)^i) ≤ 41 :=
    (hg.summable.sum_le_tsum A (fun _ _ => by positivity)).trans (by rw [hg.tsum_eq];norm_num)
  have he : (∑ i ∈ A, (40/41:ℝ)^i) = ∑ S ∈ window 93, (40/41:ℝ)^(S-168832) :=
    Finset.sum_image hi
  rw [he] at hu
  unfold price
  rw [← mul_sum]
  linarith only [hu]

#print axioms gain
#print axioms initial_loss
#print axioms price_bound

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Shorter
end