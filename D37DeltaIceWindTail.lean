module
public import D37DeltaCrossWait
import all ResetWait
import all D37ForwardWait
import all Level.Five.GateNarrowForecastClockLaw

/-! An integer certificate bounds the lower waiting tail at date 92.
There are 14730 gaps, so the central atom has index 29459. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Wind
open Finset CollatzPosDens.Level.FixedTime Five Fourth
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable {n a i : ℕ}

noncomputable def prob (n : ℕ) : ℝ := (n.choose 14729:ℝ) * ((2:ℝ)^(n+1))⁻¹

private theorem adj (hn : n < 29458) :
    prob n * ((n:ℝ)+1) = prob (n+1) * (2*((n:ℝ)+1-14729)) := by
  rcases lt_or_ge (n+1) 14729 with ht|ht
  · simp [prob,Nat.choose_eq_zero_of_lt ht,Nat.choose_eq_zero_of_lt (by omega : n < 14729)]
  have h := congrArg (fun v : ℕ => (v:ℝ)) (Nat.choose_mul_succ_eq n 14729)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
  unfold prob
  rw [pow_succ _ (n+1),mul_inv]
  linarith only [congrArg (fun x : ℝ => x*((2:ℝ)^(n+1))⁻¹) h]

private theorem decay {r : ℝ} (hn : n < 29458)
    (hr : 2*((n:ℝ)+1-14729) ≤ r*((n:ℝ)+1)) :
    prob n ≤ r * prob (n+1) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)+1)
  rw [adj hn]
  have hp : 0 ≤ prob (n+1) := by unfold prob; positivity
  linarith only [mul_le_mul_of_nonneg_left hr hp]

def toll : ℕ → ℕ
  | 0 => 2380952381
  | j+1 => toll j * (29458-j)/29458+1

private theorem rounded (hi : i ≤ 520) :
    prob (29458-i) ≤ (toll i:ℝ)/1000000000000 := by
  induction i with
  | zero =>
    have h := Smooth.cdf_bound (k:=14729) (D:=210) (by decide) (by decide) 29458
    rw [Smooth.cdf_step] at h
    rw [toll,Nat.sub_zero,prob]
    exact h.trans (by norm_num)
  | succ i ih =>
    let n := 29458-(i+1)
    have he : n+1=29458-i := by unfold n; omega
    have hq : (n:ℝ)+1=29458-i := by
      have h : (n:ℝ)+1+i=29458 := by exact_mod_cast (show n+1+i=29458 by omega)
      exact eq_sub_of_add_eq h
    have hu : (n:ℝ)+1 ≤ 29458 := by linarith only [hq,Nat.cast_nonneg (α:=ℝ) i]
    have hr : 2*((n:ℝ)+1-14729) ≤ ((29458-(i:ℝ))/29458)*((n:ℝ)+1) := by
      linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) i),
        congrArg (fun x : ℝ => x*i) hq,hq]
    have hh : 0 ≤ 29458-(i:ℝ) := by rw [← hq]; positivity
    have h := decay (n:=n) (by unfold n;omega) hr
    rw [he] at h
    have hb : toll i * (29458-i) ≤ toll (i+1)*29458 := by
      rw [toll]
      have h₁ := Nat.mod_add_div (toll i*(29458-i)) 29458
      have h₂ := Nat.mod_lt (toll i*(29458-i)) (by decide : 0 < 29458)
      rw [Nat.mul_comm (_+1) 29458]
      omega
    have hb' : (toll i:ℝ) * (29458-i) ≤ (toll (i+1):ℝ)*29458 := by
      have he : (29458:ℝ)-i = ((29458-i:ℕ):ℝ) := by
        rw [Nat.cast_sub (by omega : i≤29458),Nat.cast_ofNat]
      rw [he]
      exact_mod_cast hb
    exact h.trans ((mul_le_mul_of_nonneg_left (ih (by omega)) (div_nonneg hh (by norm_num))).trans
      (by linarith only [hb']))

private theorem small : prob 28938 ≤ 0.000024 := by
  have h := rounded (le_refl 520)
  exact h.trans ((div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (show toll 520 ≤ 24000000 by decide +kernel)) (by norm_num)).trans
    (by norm_num))

noncomputable def ratio : ℝ := 56/57

theorem ratio_pos : 0 < ratio := by norm_num [ratio]
theorem ratio_lt : ratio < 1 := by norm_num [ratio]

private theorem mass (hn : n ≤ 28938) :
    prob n ≤ 0.000024 * ratio^(28938-n) := by
  refine Nat.decreasingInduction (motive := fun n _ => prob n ≤ 0.000024 * ratio^(28938-n))
    ?_ ?_ hn
  · intro n hn ih
    have hd : (n:ℝ) + 1 ≤ 28938 := by exact_mod_cast hn
    have h := decay (r:=ratio) (by omega : n < 29458) (by unfold ratio;linarith only [hd])
    rw [show 28938-n=28938-(n+1)+1 by omega,pow_succ]
    exact h.trans ((mul_le_mul_of_nonneg_left ih ratio_pos.le).trans_eq (by ring))
  · simpa using small

theorem cumulative (hn : n ≤ 28939) :
    waitAvg 14730 (finishBy n) 0 ≤ 0.001368 * ratio^(28939-n) := by
  induction n with
  | zero =>
    rw [waitAvg_finishBy]
    have h := ratio_pos
    simp [bmass,allWords]
    positivity
  | succ n ih =>
    have h := Smooth.cdf_step 14729 n
    change waitAvg 14730 (finishBy (n+1)) 0 - waitAvg 14730 (finishBy n) 0 = prob n at h
    have hb := ih (by omega)
    rw [show 28939-n=28938-n+1 by omega,pow_succ] at hb
    rw [show 28939-(n+1)=28938-n by omega]
    unfold ratio at hb ⊢
    have ha := mass (by omega : n ≤ 28938)
    unfold ratio at ha
    linarith only [hb,h,ha]

#print axioms cumulative

end CollatzLocal.Narrow.DensityRoute.Port.Clock.Wind
end
