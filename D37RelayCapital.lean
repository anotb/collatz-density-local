module
public import D37RelayWalk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option exponentiation.threshold 500000

namespace Secondary.Growth

/-- A local presentation of the existing Wide depth-independent support.
A side term is zero at zero credit or at an ordinary multiple of three. -/
def rSide (x : ℕ) := if x%3=1 then 206874221 else 387518636

structure Support (w : ℕ → ℕ → ℕ) : Prop where
  low : ∀ y, 156604 ≤ w 0 y
  high : ∀ i y, i≤13 → w i y ≤ 134217727
  row : ∀ i y, i≤13 →
    268435456*w i y ≤ 76501058*w (next i) (up y) +
      if y%3≠0 ∧ 0 < i then rSide y*w (side i y) (first y) else 0

def σ : ℝ := 115/127
def H (x : ℕ) := (3*(x:ℝ)+1)/4
def coeff := e (-D)/156604
def power (y : ℕ) := (H y)^(-σ)
def capital (w : ℕ → ℕ → ℕ) (i y : ℕ) := coeff*w i y*power y
def wage (w : ℕ → ℕ → ℕ) (θ : ℝ) (y : ℕ) := capital w (label θ y) y

variable {x y i : ℕ} {θ : ℝ} {w : ℕ → ℕ → ℕ}

theorem H_pos (x : ℕ) : 0 < H x := by unfold H;positivity
theorem coeff_pos : 0 < coeff := div_pos (e_pos _) (by norm_num)
theorem power_pos (y : ℕ) : 0 < power y := Real.rpow_pos_of_pos (H_pos y) _
theorem wage_nn (w : ℕ → ℕ → ℕ) (θ : ℝ) (y : ℕ) : 0 ≤ wage w θ y :=
  mul_nonneg (mul_nonneg coeff_pos.le (Nat.cast_nonneg _)) (power_pos _).le

private theorem compare {s v : ℝ} (hs : 0<s) (hv : 0≤v)
    (h : v^127 ≤ (s^115)⁻¹) : v ≤ s^(-σ) := by
  apply (pow_le_pow_iff_left₀ hv (by positivity) (by decide : (127:ℕ) ≠ 0)).mp
  rw [Real.rpow_neg hs.le,inv_pow,← Real.rpow_mul_natCast hs.le,
    show σ*(↑(127:ℕ):ℝ) = ↑(115:ℕ) by norm_num [σ],Real.rpow_natCast]
  exact h

theorem r_up : (76501058:ℝ)/268435456 ≤ (4:ℝ)^(-σ) :=
  compare (by norm_num) (by norm_num) (by norm_num)

theorem r_one : (206874221:ℝ)/268435456 ≤ (4/3:ℝ)^(-σ) :=
  compare (by norm_num) (by norm_num) (by norm_num)

theorem r_two : (387518636:ℝ)/268435456 ≤ (2/3:ℝ)^(-σ) :=
  compare (by norm_num) (by norm_num) (by norm_num)

theorem rises (y : ℕ) :
    (76501058:ℝ)/268435456*power y ≤ power (up y) := by
  have h : H (up y)=4*H y := by unfold H up;push_cast;ring
  rw [power,power,h,Real.mul_rpow (by norm_num) (H_pos y).le]
  exact mul_le_mul_of_nonneg_right r_up (power_pos y).le

theorem branches (hy : y%3≠0) :
    (rSide y:ℝ)/268435456*power y ≤ power (first y) := by
  have hh : 3*(first y:ℝ)+1=2^gap y*y := by exact_mod_cast first_identity hy
  have hr : H (first y) ≤ (2^gap y/3:ℝ)*H y := by
    unfold H
    rw [hh]
    linarith only [show (0:ℝ) ≤ 2^gap y by positivity]
  have hv : (rSide y:ℝ)/268435456 ≤ (2^gap y/3:ℝ)^(-σ) := by
    unfold rSide gap
    split
    · norm_num
      exact r_one
    · norm_num
      have h₂ := r_two
      norm_num at h₂
      exact h₂
  unfold power
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (H_pos _) hr
    (by norm_num [σ] : -σ≤0))
  rw [Real.mul_rpow (by positivity) (H_pos _).le]
  exact mul_le_mul_of_nonneg_right hv (power_pos _).le

theorem balance_at (hs : Support w) (hi : i ≤ 13) (hn : ¬ Stop y) :
    capital w i y ≤ capital w (next i) (up y) +
      (if Take i y then capital w (side i y) (first y) else 0) := by
  have hu := mul_le_mul_of_nonneg_left (rises y)
    (mul_nonneg coeff_pos.le (Nat.cast_nonneg (α:=ℝ) (w (next i) (up y))))
  have h := hs.row i y hi
  have hc : 0 ≤ coeff*power y := mul_nonneg coeff_pos.le (power_pos _).le
  unfold capital
  by_cases ht : y%3≠0 ∧ 0 < i
  · have ha : Take i y := ⟨lt_of_not_ge (fun hh => hn ⟨hh,ht.1⟩),ht⟩
    rw [ite_eq_left ht] at h
    rw [ite_eq_left ha]
    have h₁ : (268435456:ℝ)*w i y ≤
        76501058*w (next i) (up y) + (rSide y:ℝ)*w (side i y) (first y) := by
      exact_mod_cast h
    have hv := mul_le_mul_of_nonneg_left (branches ht.1)
      (mul_nonneg coeff_pos.le (Nat.cast_nonneg (α:=ℝ) (w (side i y) (first y))))
    linarith only [hu,hv,mul_le_mul_of_nonneg_left h₁ hc]
  · have ha : ¬ Take i y := fun he => ht he.2
    rw [ite_eq_right ht,add_zero] at h
    rw [ite_eq_right ha,add_zero]
    have h₁ : (268435456:ℝ)*w i y ≤ 76501058*w (next i) (up y) := by exact_mod_cast h
    linarith only [hu,mul_le_mul_of_nonneg_left h₁ hc]

theorem weight_eq (hy : 0 < y) : (y:ℝ)^(-σ) = e (dWide*bits y)/y := by
  rw [show -σ= -(1-dWide) by norm_num [σ,dWide]]
  exact power_weight hy dWide

theorem entrance (s : Support w) (h : Root θ x) : reward x ≤ capital w 0 (first x) := by
  have hx : 0<(x:ℝ) := by exact_mod_cast h.1.odd.pos
  have hh : H (first x) ≤ x := by
    have he : 3*(first x:ℝ)+1=2^gap x*x := by exact_mod_cast first_identity h.1.unit
    unfold H
    rw [he,div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm (x:ℝ)]
    exact mul_le_mul_of_nonneg_right (by unfold gap;split <;> norm_num) hx.le
  have hp : (x:ℝ)^(-σ) ≤ power (first x) :=
    Real.rpow_le_rpow_of_nonpos (H_pos _) hh (by norm_num [σ])
  have hw : e (-D) ≤ coeff*w 0 (first x) := by
    rw [coeff,div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast s.low (first x)) (e_pos _).le
  refine le_trans (le_of_eq ?_) (mul_le_mul hw hp (by positivity)
    (mul_nonneg coeff_pos.le (Nat.cast_nonneg _)))
  rw [weight_eq h.1.odd.pos,reward,sub_eq_add_neg,e_add]
  ring

theorem terminal (s : Support w) (h : Walk θ i y) :
    capital w i y ≤ ticket y := by
  have hy : 0 < (y:ℝ) := by exact_mod_cast h.odd.pos
  have ht : y<2^14237 := h.size.1.trans_le (by unfold top;decide +kernel)
  have hu : bits y<14237 := by exact_mod_cast bits_lt h.odd.pos ht
  have he : coeff*w i y ≤ e (-D)*2^10 := by
    have hf : (w i y:ℝ) ≤ 156604*2^10 := by
      exact_mod_cast (s.high i y h.cap).trans (by decide : 134217727≤156604*2^10)
    refine (mul_le_mul_of_nonneg_left hf coeff_pos.le).trans_eq ?_
    unfold coeff
    ring
  have hv : power y ≤ 2*(y:ℝ)^(-σ) := by
    have hh : (y:ℝ)/2 ≤ H y := by unfold H;linarith only [hy]
    refine le_trans (Real.rpow_le_rpow_of_nonpos (by positivity) hh
      (by norm_num [σ] : -σ≤0)) ?_
    rw [Real.div_rpow hy.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
      div_inv_eq_mul,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ)≤2) (by norm_num [σ] : σ≤1)).trans_eq (Real.rpow_one _)
  refine (mul_le_mul he hv (power_pos _).le
    (mul_nonneg (e_pos _).le (by positivity))).trans ?_
  rw [weight_eq h.odd.pos,ticket]
  have hh : e (-D+11+dWide*bits y) ≤ e (753+c₀*(bits y-14233)) :=
    e_mono (by unfold dWide D c₀;linarith only [hu])
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hh hy.le)
  rw [e_add,e_add,show e 11=(2:ℝ)^11 from e_nat 11]
  ring

#print axioms balance_at
#print axioms entrance
#print axioms terminal
end Secondary.Growth

end
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact
end
