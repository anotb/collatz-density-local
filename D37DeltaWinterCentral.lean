module
public import D37Clock29Visit
import all D37ForwardWait
import all D37Clock29Wait
import all ResetWait
import all Level.Five.GateNarrowForecastClockLaw
import Mathlib.Tactic.Ring

/-! Start the same clock comparison five dates earlier. The correction
below comes from keeping a fourth falling factorial in the lower
bound for adjacent binomial masses. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Earlier
open Finset CollatzPosDens.Level.FixedTime Five Fourth
open Forward (p p_nonneg center x x_nonneg)
open Shorter (initial edge edge_test)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
variable {k i n K S : ℕ}

private theorem adjacent (hk : 639630 ≤ k) (hi : i ≤ 1377) :
    (1-(i:ℝ)/1277800) * p k i ≤ p k (i+1) := by
  let a := 2*k-(i+1)
  have he : 2*k-i = a+1 := by unfold a; omega
  have hc : k ≤ a+1 := by omega
  have hm : ((a.choose k):ℝ) * ((a:ℝ)+1) = ((a+1).choose k:ℝ) * ((a:ℝ)+1-k) := by
    have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq a k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hc,Nat.cast_add,Nat.cast_one] at h
    exact h
  have hq : (a:ℝ)+1 = 2*(k:ℝ)-i := by
    have h : ((a+1+i:ℕ):ℝ) = ((2*k:ℕ):ℝ) := by exact_mod_cast (show a+1+i = 2*k by omega)
    push_cast at h
    linarith
  have hd : (a:ℝ)+1 ≥ 1277800 := by exact_mod_cast (by omega : a+1 ≥ 1277800)
  have hp : (1-(i:ℝ)/1277800) * ((a:ℝ)+1) ≤ 2*((a:ℝ)+1-k) := by
    linarith only [hq,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) i)]
  have hle := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg ((a+1).choose k) (α:=ℝ))
  rw [p,p,he]
  change (1-(i:ℝ)/1277800) * (((a+1).choose k:ℝ)/2^(a+1+1)) ≤ (a.choose k:ℝ)/2^(a+1)
  rw [pow_succ _ (a+1),← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (a:ℝ)+1 by positivity)
  linarith only [congrArg (fun z : ℝ => z*2^(a+1)) hm,
    mul_le_mul_of_nonneg_right hle (by positivity : (0:ℝ) ≤ 2^(a+1))]


noncomputable def envelope (v : ℝ) :=
  1 - v*(v-1)/(2*1277800) + 0.34*v*(v-1)*(v-2)*(v-3)/(4*1277800^2)

noncomputable def partialMass (v : ℝ) :=
  v - v*(v-1)*(v-2)/(6*1277800) + 0.34*v*(v-1)*(v-2)*(v-3)*(v-4)/(20*1277800^2)

theorem difference (hi : i ≤ 1377) :
    envelope ((i:ℝ)+1) ≤ (1-(i:ℝ)/1277800) * envelope i := by
  have hv : (i:ℝ) ≤ 1377 := by exact_mod_cast hi
  have hl : 0 ≤ (i:ℝ)*(i-1) := by
    rcases Nat.eq_zero_or_pos i with h|h
    · simp [h]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))
  have hh : 0 ≤ (2-4*0.34)*1277800 - 0.34*((i:ℝ)-2)*(i-3) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ (1377:ℝ)+i by positivity),
      Nat.cast_nonneg (α:=ℝ) i]
  have hq := mul_nonneg hl (add_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hh)
    (by norm_num : (0:ℝ) ≤ 8*0.34*1277800))
  unfold envelope
  linarith only [hq]

private theorem atom (hk : 639630 ≤ k) (hi : i ≤ 1377) :
    envelope i * p k 0 ≤ p k i := by
  induction i with
  | zero => simp [envelope]
  | succ i ih =>
    have ht : (i:ℝ) ≤ 1377 := by exact_mod_cast (by omega : i ≤ 1377)
    have h₀ : 0 ≤ 1-(i:ℝ)/1277800 := by linarith only [ht]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (ih (by omega)) h₀).trans
      (adjacent hk (by omega)))
    rw [← mul_assoc,Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (difference (by omega)) (p_nonneg _ _)

private theorem accumulate (hk : 639630 ≤ k) (hi : i ≤ 1378) :
    partialMass i * p k 0 ≤
      waitAvg (k+1) (finishBy (2*k+1)) 0 - waitAvg (k+1) (finishBy (2*k+1-i)) 0 := by
  induction i with
  | zero => simp [partialMass]
  | succ i ih =>
    have he := Smooth.cdf_step k (2*k-i)
    rw [show 2*k-i+1 = 2*k+1-i by omega] at he
    have hx := atom hk (by omega : i ≤ 1377)
    conv at hx => rhs; rw [p]
    rw [div_eq_mul_inv _ ((2:ℝ)^(2*k-i+1)), show 2*k-i+1 = 2*k+1-i by omega] at hx
    have hm : partialMass ((i:ℝ)+1) = partialMass i + envelope i := by
      unfold partialMass envelope
      ring
    rw [show 2*k+1-(i+1) = 2*k-i by omega,Nat.cast_succ,hm]
    linarith only [ih (by omega),he,hx]

private theorem high (hn : 639631 ≤ n) :
    1/2 + 299 * (1 / √(n:ℝ)) ≤ 1 - waitAvg n (finishBy (2*n-1349)) 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := seed_half (h := k+1) (S := 2*k+1) (by omega)
  rw [← waitAvg_complement] at h
  have ha := accumulate (by omega : 639630 ≤ k) (by decide : 1348 ≤ 1378)
  rw [show 2*(k+1)-1349 = 2*k+1-1348 by omega]
  norm_num only [Nat.cast_ofNat] at ha
  unfold partialMass at ha
  have hc := Forward.center (by omega : 12 ≤ k)
  rw [div_eq_mul_inv] at hc
  rw [one_div (√((k.succ:ℕ):ℝ))]
  linarith only [h,ha,hc,Forward.p_nonneg k 0]


private theorem low (hn : 639631 ≤ n) :
    1/2 + 262 * (1 / √(n:ℝ)) ≤ 1 - waitAvg n (finishBy (2*n-1099)) 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := seed_half (h := k+1) (S := 2*k+1) (by omega)
  rw [← waitAvg_complement] at h
  have ha := accumulate (by omega : 639630 ≤ k) (by decide : 1098 ≤ 1378)
  rw [show 2*(k+1)-1099 = 2*k+1-1098 by omega]
  norm_num only [Nat.cast_ofNat] at ha
  unfold partialMass at ha
  have hc := Forward.center (by omega : 12 ≤ k)
  rw [div_eq_mul_inv] at hc
  rw [one_div (√((k.succ:ℕ):ℝ))]
  linarith only [h,ha,hc,Forward.p_nonneg k 0]


private theorem start_mark (hK : 742384 ≤ K) {a : ℕ} (ha : a ≤ 1348)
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

theorem gain (hK : 742384 ≤ K) (S : ℕ) :
    (1/2 + 299*x K) * initial S ≤ waitAvg (K-102753) (edge K) S := by
  have hn : 639631 ≤ K-102753 := by omega
  rw [Shorter.initial]
  split
  · rw [mul_one]
    exact (high hn).trans (start_mark hK (le_refl 1348) (by omega))
  split
  · have h := (low hn).trans (start_mark (S := S) hK (by decide : 1098 ≤ 1348) (by omega))
    change 1/2 + 262*x K ≤ _ at h
    have h₀ : (799:ℝ) ≤ √((K-102753:ℕ):ℝ) := by
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast (by omega : 799^2 ≤ K-102753)
    have hx : x K ≤ 1/799 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<799) h₀
    linarith only [h,hx]
  rw [mul_zero]
  exact ((edge_test K).avg _ _).1


theorem gain_le (hK : 742384 ≤ K) : 1/2 + 299*x K ≤ 1 := by
  have ha := high (by omega : 639631 ≤ K-102753)
  exact ha.trans (sub_le_self _ (((finishBy_test _).avg _ _).1))

#print axioms difference
#print axioms gain
#print axioms gain_le
end CollatzLocal.Narrow.DensityRoute.Port.Clock.Earlier
end
