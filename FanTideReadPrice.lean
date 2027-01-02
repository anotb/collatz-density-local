module
public import FanTideReadDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The singleton decoder law conditional on the common terminal trits. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Read
open Look Finset

set_option maxHeartbeats 1200000

def coin (z : ℕ) (e : Bool) : ℝ := probBit (chi z) e

theorem chi_congr {x y : ℕ} (h : x%243 = y%243) : chi x = chi y := by
  unfold chi
  rw [← maskH_mod243 x,← maskW_mod x,h,maskH_mod243,maskW_mod]

theorem chi_abs {z : ℕ} (hz : z%3 ≠ 0) : |chi z| ≤ 1/2 := by
  obtain ⟨ha,hb⟩ := maskH_bounds _ hz
  rw [chi,mul_div_assoc]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem coin_pos {z : ℕ} (hz : z%3 ≠ 0) (e : Bool) : 0 < coin z e := by
  obtain ⟨ha,hb⟩ := abs_le.mp (chi_abs hz)
  cases e <;> norm_num [coin,probBit,sg] <;> linarith

theorem maskP_coin (x : ℕ) (e : Bool) (h : move x e % 3 ≠ 0) :
    maskP x e = coin (move x e) e := by
  have hw : maskW (move x e) / maskW (move x e) = 1 := div_self (maskW_pos _ h).ne'
  cases e with
  | false =>
    simp only [maskP,coin,probBit,chi,sg,Bool.false_eq_true,↓reduceIte,sub_div,mul_div_assoc]
    rw [hw]
    ring
  | true =>
    simp only [maskP,coin,probBit,chi,sg,↓reduceIte,mul_div_assoc]
    ring

theorem signedBias_abs (A : Finset ℕ) (r : ℕ → ℕ) (x i : ℕ) :
    |signedBias A r x i| ≤ 1 := by
  have hs : |sg (digit (r x) i)| = 1 := by cases digit (r x) i <;> norm_num [sg]
  rw [signedBias,abs_mul,hs,one_mul]
  exact abs_le.mpr (Forecast.bias_bounds _ _ _ _)

theorem B_abs {x : ℕ} {e : Bool} (hx : x%3 ≠ 0) (he : legal x e) : |B x e| ≤ 1/2 := by
  rw [B,abs_mul,show |sg e|=1 by cases e <;> norm_num [sg],one_mul]
  exact chi_abs (next_unit hx he)

theorem factor_pos (A : Finset ℕ) (r : ℕ → ℕ) (x i : ℕ)
    {y : ℕ} {e : Bool} (hy : y%3 ≠ 0) (he : legal y e) :
    0 < 1+B y e*signedBias A r x i := by
  have h := mul_le_mul (B_abs hy he) (signedBias_abs A r x i)
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  linarith only [(abs_le.mp h).1]

theorem den_pos (A : Finset ℕ) (r : ℕ → ℕ) (x i : ℕ)
    {y : ℕ} {w : List Bool} (hy : y%3 ≠ 0) (hw : good y w) :
    0 < den A r x i y w := by
  induction w generalizing y with
  | nil => exact zero_lt_one
  | cons e w ih =>
    rw [den]
    exact mul_pos (factor_pos A r x _ hy hw.1) (ih (next_unit hy hw.1) hw.2)

private theorem single_mix (z a : ℝ) (d e : Bool) :
    2 * (probBit z false * probBit a ((d ^^ e) ^^ false) +
         probBit z true * probBit a ((d ^^ e) ^^ true)) =
      1+sg e*z*(sg d*a) := by
  cases d <;> cases e <;> norm_num [probBit,sg] <;> ring

theorem D_coin {A : Finset ℕ} (r : ℕ → ℕ) {x : ℕ} (hx : x ∈ A) (i k z : ℕ) (e : Bool) :
    D A r (coin z) x i 1 k [e] = 1 + sg e * chi z * signedBias A r x i := by
  have hp := Nat.mod_lt (r x) (Nat.two_pow_pos i)
  have hc : 0 < Forecast.weight A r i (r x % 2^i) := cohort_pos r hx i
  have sum_one (f : List Bool → ℝ) : ∑ w ∈ words 1, f w = f [false] + f [true] := by
    rw [show words 1 = {[false], [true]} by decide +kernel]
    simp
  rw [D,sum_one,Nat.pow_one,← bit_digit]
  simp only [singleton_shift,theta_bias hp hc,qprod,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,pow_one]
  exact single_mix _ _ _ _

#print axioms maskP_coin
#print axioms den_pos
#print axioms D_coin
end CollatzLocal.TritCube.Path.Fan.Tide.Read
end
end
