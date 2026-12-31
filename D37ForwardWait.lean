module

public import D37ClockLower
import all ResetWait
import all Level.Five.GateNarrowForecastClockLaw

/-! Retain the whole backward lower-edge test. In addition to its median,
    use the first 1378 central waiting-time atoms. -/

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward

open Finset CollatzPosDens.Level.FixedTime Five Fourth
open Active (d lo hi window curQ mem_window)
open JointClock (Design finalMark final_test)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {k n K S i : ℕ}

def design : Design := ⟨15999,27190,by decide,by decide,by decide⟩

noncomputable def x (K : ℕ) : ℝ := 1 / √((K-102753 : ℕ):ℝ)

theorem x_nonneg (K : ℕ) : 0 ≤ x K := by unfold x; positivity

noncomputable def initial (S : ℕ) : ℝ :=
  if 2*102753 ≤ S + 14622 ∧ S ≤ 2*102753 + 48000 then 1 else 0

noncomputable def edge (K S : ℕ) : ℝ := if 2*K ≤ S+16000 then 1 else 0

theorem initial_test : ForecastTest initial := by
  intro S
  unfold initial
  split <;> norm_num

theorem edge_test (K : ℕ) : ForecastTest (edge K) := by
  intro n
  unfold edge
  split <;> norm_num

theorem edge_mono (K : ℕ) : Monotone (edge K) := by
  intro a b h
  unfold edge
  split_ifs <;> first | omega | norm_num

theorem dates : d 93 = 91187 ∧ d (93+3) = 102753 ∧ curQ 93 = 11566 :=
  by decide +kernel

theorem initial_loss (hs : S ∈ window 93) :
    1 - waitAvg (curQ 93) initial S ≤ 1 / 10^10 := by
  rw [dates.2.2]
  rw [mem_window,dates.1, show lo 93 = 13542 by decide +kernel,
    show hi 93 = 15779 by decide +kernel] at hs
  have hi := waitAvg_interval (t := S) (L := 22051) (R := 33132)
    initial_test 11566 (fun i h₁ h₂ => by rw [initial,ite_eq_left (by omega)])
  have hl := (waitAvg_too_early (n := 11566) (L := 22051) (x := 540)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 26 (by norm_num))
  have hr := (waitAvg_too_late (n := 11566) (L := 33132) (x := 5000)
    (by decide) (by norm_num) (by norm_num)).trans (exp_le_pow 26 (by norm_num))
  linarith only [hi,hl,hr]

private theorem central (hd : 12 ≤ k) :
    279^2 * (4*16 ^ k) ≤ 1000^2 * k * (Nat.centralBinom k) ^ 2 := by
  induction k, hd using Nat.le_induction with
  | base => decide +kernel
  | succ k _ ih =>
    rw [pow_succ 16 k]
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
    calc
      (k + 1) * (279^2 * (4*(16 ^ k * 16))) =
          (k+1) * (279^2 * (4 * 16^k) * 16) := by ring
      _ ≤ (k + 1) * (1000^2 * k * k.centralBinom ^ 2 * 16) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
      _ ≤ (k + 1) * (1000^2 * k * k.centralBinom ^ 2 * 16) + 4000000 * k.centralBinom ^ 2 :=
        Nat.le_add_right _ _
      _ = 1000^2 * (2 * (2 * k + 1) * k.centralBinom) ^ 2 := by ring
      _ = _ := by
        rw [← Nat.succ_mul_centralBinom_succ, Nat.succ_eq_add_one]
        ring

private noncomputable def p (k i : ℕ) : ℝ :=
  ((2*k-i).choose k : ℝ) / 2^(2*k-i+1)

private theorem p_nonneg (k i : ℕ) : 0 ≤ p k i := by unfold p; positivity

private theorem center (hk : 12 ≤ k) : 279 / √((k+1:ℕ):ℝ) ≤ 1000 * p k 0 := by
  rw [p,Nat.sub_zero,← mul_div_assoc]
  have hs : 0 < √((k+1:ℕ):ℝ) := by positivity
  rw [div_le_div_iff₀ hs (by positivity)]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  have he : ((2:ℝ)^(2*k+1))^2 = 4 * 16^k := by
    rw [← pow_mul,show (2*k+1)*2 = 2+4*k by omega,pow_add,pow_mul]
    norm_num
  have h : (279:ℝ)^2*(4*16^k) ≤ 1000^2 * (k:ℝ) * ((2*k).choose k : ℝ)^2 := by
    exact_mod_cast (show 279^2*(4*16^k) ≤ 1000^2*k*((2*k).choose k)^2 from central hk)
  rw [mul_pow,he,mul_pow,Real.sq_sqrt (by positivity),Nat.cast_add,Nat.cast_one]
  linarith only [h,sq_nonneg ((2*k).choose k : ℝ)]

private theorem adjacent (hk : 840639 ≤ k) (hi : i ≤ 1377) :
    (1-(i:ℝ)/1679000) * p k i ≤ p k (i+1) := by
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
  have hd : (a:ℝ)+1 ≥ 1679000 := by exact_mod_cast (by omega : a+1 ≥ 1679000)
  have hp : (1-(i:ℝ)/1679000) * ((a:ℝ)+1) ≤ 2*((a:ℝ)+1-k) := by
    linarith only [hq,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) i)]
  have hle := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg ((a+1).choose k) (α:=ℝ))
  rw [p,p,he]
  change (1-(i:ℝ)/1679000) * (((a+1).choose k:ℝ)/2^(a+1+1)) ≤ (a.choose k:ℝ)/2^(a+1)
  rw [pow_succ _ (a+1),← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (a:ℝ)+1 by positivity)
  linarith only [congrArg (fun z : ℝ => z*2^(a+1)) hm,
    mul_le_mul_of_nonneg_right hle (by positivity : (0:ℝ) ≤ 2^(a+1))]

private theorem atom (hk : 840639 ≤ k) (hi : i ≤ 1377) :
    (1-(i:ℝ)*(i-1)/3358000) * p k 0 ≤ p k i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht : (i:ℝ) ≤ 1377 := by exact_mod_cast (by omega : i ≤ 1377)
    have h₀ : 0 ≤ 1-(i:ℝ)/1679000 := by linarith only [ht]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (ih (by omega)) h₀).trans
      (adjacent hk (by omega)))
    rw [← mul_assoc,Nat.cast_succ]
    apply mul_le_mul_of_nonneg_right _ (p_nonneg _ _)
    have hh : 0 ≤ (i:ℝ)*(i-1) := by
      rcases Nat.eq_zero_or_pos i with h | h
      · simp [h]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h))
    linarith only [mul_nonneg hh (Nat.cast_nonneg (α:=ℝ) i)]

private theorem accumulate (hk : 840639 ≤ k) (hi : i ≤ 1378) :
    (i - (i:ℝ)*(i-1)*(i-2)/10074000) * p k 0 ≤
      waitAvg (k+1) (finishBy (2*k+1)) 0 - waitAvg (k+1) (finishBy (2*k+1-i)) 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he := Smooth.cdf_step k (2*k-i)
    rw [show 2*k-i+1 = 2*k+1-i by omega] at he
    have hx := atom hk (by omega : i ≤ 1377)
    conv at hx => rhs; rw [p]
    rw [div_eq_mul_inv _ ((2:ℝ)^(2*k-i+1)), show 2*k-i+1 = 2*k+1-i by omega] at hx
    rw [show 2*k+1-(i+1) = 2*k-i by omega,Nat.cast_succ]
    linarith only [ih (by omega),he,hx]

theorem gain_base (hn : 840640 ≤ n) :
    1/2 + 310 * (1 / √(n:ℝ)) ≤ 1 - waitAvg n (finishBy (2*n-1379)) 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := seed_half (h := k+1) (S := 2*k+1) (by omega)
  rw [← waitAvg_complement] at h
  have ha := accumulate (by omega : 840639 ≤ k) (le_refl 1378)
  rw [show 2*(k+1)-1379 = 2*k+1-1378 by omega]
  norm_num only [Nat.cast_ofNat] at ha
  have hc := center (by omega : 12 ≤ k)
  rw [div_eq_mul_inv] at hc
  rw [one_div (√((k.succ:ℕ):ℝ))]
  linarith only [h,ha,hc,p_nonneg k 0]

theorem gain_le (hK : 943393 ≤ K) : 1/2 + 310*x K ≤ 1 := by
  have h := gain_base (by omega : 840640 ≤ K-102753)
  exact h.trans (sub_le_self _ (((finishBy_test _).avg _ _).1))

theorem gain (hK : 943393 ≤ K) (S : ℕ) :
    (1/2 + 310*x K) * initial S ≤ waitAvg (K-102753) (edge K) S := by
  rw [initial]
  split
  · rename_i h
    rw [mul_one]
    let n := K-102753
    let L := 2*n-1379
    have h₀ := Marked.geometric_total n
    have hn : 840640 ≤ n := by unfold n; omega
    refine (gain_base hn).trans ?_
    change 1 - waitAvg n (finishBy L) 0 ≤ waitAvg n (edge K) S
    rw [waitAvg,waitAvg,← h₀.tsum_eq, ← h₀.summable.tsum_sub ((finishBy_test L).summable n 0)]
    refine (h₀.summable.sub ((finishBy_test L).summable n 0)).tsum_le_tsum (fun w => ?_)
      ((edge_test K).summable n S)
    have he : 1 - finishBy L (0+w.val.valSum) ≤ edge K (S+w.val.valSum) := by
      unfold finishBy edge L n
      split_ifs <;> first | omega | norm_num
    linarith only [mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ ((2:ℝ)^w.val.valSum)⁻¹)]
  rw [mul_zero]
  exact ((edge_test K).avg _ _).1

#print axioms initial_loss
#print axioms gain_base
#print axioms gain

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Forward
end