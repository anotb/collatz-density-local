module
public import D37Clock29Visit
import all D37ForwardWait
import all D37Clock29Wait
import all ResetWait
import all Level.Five.GateNarrowForecastClockLaw
import Mathlib.Tactic.Ring

/-! A lower sum for the 1348 central waiting-time atoms. Each ratio
is rounded down before the next neighboring atom is priced. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clock.Cross
open Finset CollatzPosDens.Level.FixedTime Five Fourth
open Forward (p p_nonneg center x x_nonneg)
open Shorter (initial edge edge_test)
set_option maxRecDepth 26000
set_option maxHeartbeats 4000000
variable {k i n K S : ℕ}


def weights (D : ℕ) : ℕ → ℕ × ℕ
  | 0 => (10000000000,0)
  | i+1 =>
    let v := weights D i
    ((D-i)*v.1/D, v.2+v.1)

variable {D a H : ℕ}

private theorem adjacent (hk : D+1378 ≤ 2*k) (hd₀ : 2000 ≤ D) (hi : i ≤ 1377) :
    (1-(i:ℝ)/D) * p k i ≤ p k (i+1) := by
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
  have hd : (a:ℝ)+1 ≥ D := by exact_mod_cast (by omega : a+1 ≥ D)
  have hD : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hp : (1-(i:ℝ)/D) * ((a:ℝ)+1) ≤ 2*((a:ℝ)+1-k) := by
    have u := mul_le_mul_of_nonneg_right hd (div_nonneg (Nat.cast_nonneg (α:=ℝ) i) hD.le)
    rw [mul_div_cancel₀ _ hD.ne'] at u
    linarith only [hq,u]
  have hle := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg ((a+1).choose k) (α:=ℝ))
  rw [p,p,he]
  change (1-(i:ℝ)/D) * (((a+1).choose k:ℝ)/2^(a+1+1)) ≤ (a.choose k:ℝ)/2^(a+1)
  rw [pow_succ _ (a+1),← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (a:ℝ)+1 by positivity)
  linarith only [congrArg (fun z : ℝ => z*2^(a+1)) hm,
    mul_le_mul_of_nonneg_right hle (by positivity : (0:ℝ) ≤ 2^(a+1))]



private theorem atom (hk : D+1378 ≤ 2*k) (hd : 2000 ≤ D) (hi : i ≤ 1377) :
    ((weights D i).1:ℝ)/10000000000 * p k 0 ≤ p k i := by
  induction i with
  | zero => norm_num [weights]
  | succ i ih =>
    have hD : 0 < (D:ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hi' : i ≤ D := by omega
    have hi'' : (i:ℝ) ≤ D := by exact_mod_cast hi'
    have v : ((weights D (i+1)).1:ℝ)*D ≤ ((D:ℝ)-i)*(weights D i).1 := by
      rw [← Nat.cast_sub hi']
      exact_mod_cast (show (weights D (i+1)).1*D ≤ (D-i)*(weights D i).1 from
        Nat.div_mul_le_self ((D-i)*(weights D i).1) D)
    have w : ((weights D (i+1)).1:ℝ) ≤ (1-(i:ℝ)/D)*(weights D i).1 := by
      apply le_of_mul_le_mul_right _ hD
      rw [mul_right_comm _ _ (D:ℝ), sub_mul, div_mul_cancel₀ _ hD.ne',one_mul]
      exact v
    have hu : 0 ≤ 1-(i:ℝ)/D := sub_nonneg.mpr ((div_le_one hD).mpr hi'')
    have h := (mul_le_mul_of_nonneg_left (ih (by omega)) hu).trans (adjacent hk hd (by omega))
    linarith only [h,mul_le_mul_of_nonneg_right w (p_nonneg k 0)]

private theorem accumulate (hk : D+1378 ≤ 2*k) (hd : 2000 ≤ D) (hi : i ≤ 1378) :
    ((weights D i).2:ℝ)/10000000000 * p k 0 ≤
      waitAvg (k+1) (finishBy (2*k+1)) 0 - waitAvg (k+1) (finishBy (2*k+1-i)) 0 := by
  induction i with
  | zero => simp [weights]
  | succ i ih =>
    have he := Smooth.cdf_step k (2*k-i)
    rw [show 2*k-i+1 = 2*k+1-i by omega] at he
    have hx := atom hk hd (by omega : i ≤ 1377)
    conv at hx => rhs; rw [p]
    rw [div_eq_mul_inv _ ((2:ℝ)^(2*k-i+1)), show 2*k-i+1 = 2*k+1-i by omega] at hx
    have hm : ((weights D (i+1)).2:ℝ) = ((weights D i).2:ℝ) + (weights D i).1 := by
      exact Nat.cast_add _ _
    rw [show 2*k+1-(i+1) = 2*k-i by omega,hm]
    linarith only [ih (by omega),he,hx]


private theorem center_mass (hk : D+1380 ≤ 2*n) (hd : 2000 ≤ D) (ha : a ≤ 1348)
    (hc : H*100000000000 ≤ 279*(weights D a).2) :
    1/2 + (H:ℝ)/100 * (1 / √(n:ℝ)) ≤ 1 - waitAvg n (finishBy (2*n-(a+1))) 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := seed_half (h := k+1) (S := 2*k+1) (by omega)
  rw [← waitAvg_complement] at h
  have hs := accumulate (by omega : D+1378 ≤ 2*k) hd (by omega : a ≤ 1378)
  rw [show 2*(k+1)-(a+1) = 2*k+1-a by omega]
  have hu := Forward.center (by omega : 12 ≤ k)
  have hp : (H:ℝ)*100000000000 ≤ 279*((weights D a).2:ℝ) := by exact_mod_cast hc
  rw [div_eq_mul_inv] at hu
  rw [one_div (√((k.succ:ℕ):ℝ))]
  linarith only [h,hs,
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (weights D a).2),
    mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (√((k.succ:ℕ):ℝ))⁻¹)]

private theorem start_mark (hK : 300000 ≤ K) {a : ℕ} (ha : a ≤ 1348)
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


def Good (D H L t : ℕ) : Prop :=
  2000 ≤ D ∧ 0 < t ∧ 2*t^2 ≤ D+1380 ∧
  H*100000000000 ≤ 279*(weights D 1348).2 ∧
  L*100000000000 ≤ 279*(weights D 1098).2 ∧ 94*H ≤ 100*L+300*t

theorem lower {L t : ℕ} (v : Good D H L t) (hK : 300000 ≤ K)
    (hk : D+1380 ≤ 2*(K-102753)) :
    x K ≤ 1/t ∧ 1/2 + (H:ℝ)/100*x K ≤ 1 ∧
    ∀ S : ℕ, (1/2 + (H:ℝ)/100*x K) * initial S ≤ waitAvg (K-102753) (edge K) S := by
  obtain ⟨hd,ht,ht',hh,hl,hb⟩ := v
  have ht₀ : (0:ℝ)<t := by exact_mod_cast ht
  have ht₁ : (t:ℝ) ≤ √((K-102753:ℕ):ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by omega : t^2 ≤ K-102753)
  have hx : x K ≤ 1/t := one_div_le_one_div_of_le ht₀ ht₁
  have hg := center_mass (D:=D) (H:=H) (a:=1348) hk hd (le_refl 1348) hh
  refine ⟨hx,hg.trans (sub_le_self _ (((finishBy_test _).avg _ _).1)),?_⟩
  intro S
  rw [Shorter.initial]
  split
  · rename_i hS
    rw [mul_one]
    exact hg.trans (start_mark (S := S) hK (le_refl 1348) (by clear * - hS; omega))
  split
  · rename_i hS
    have h := (center_mass (D:=D) (H:=L) (a:=1098) hk hd (by decide : 1098 ≤ 1348) hl).trans
      (start_mark (S := S) hK (by decide : 1098 ≤ 1348) (by clear * - hS; omega))
    change 1/2 + (L:ℝ)/100*x K ≤ _ at h
    have hb' : 94*(H:ℝ) ≤ 100*L+300*t := by exact_mod_cast hb
    linarith only [h,mul_le_mul_of_nonneg_right hb' (x_nonneg K),(le_div_iff₀ ht₀).mp hx]
  rw [mul_zero]
  exact ((edge_test K).avg _ _).1

theorem good124 : Good 559894 24300 22000 529 := by
  unfold Good
  decide +kernel

theorem good125 : Good 569856 24455 22100 534 := by
  unfold Good
  decide +kernel

theorem good127 : Good 641834 25400 22400 567 := by
  unfold Good
  decide +kernel

theorem good129 : Good 724172 26400 23100 602 := by
  unfold Good
  decide +kernel

#print axioms lower
#print axioms good124
end CollatzLocal.Narrow.DensityRoute.Port.Clock.Cross
end
