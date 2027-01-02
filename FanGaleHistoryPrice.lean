module
public import FanGaleHistoryBase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Price the intermediate rank, the rounded wrap, and any trits beyond the observation. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
open scoped Classical
set_option maxHeartbeats 1850000

variable {A : Finset ℕ} {r : ℕ → ℕ} {b J R : ℕ}


private theorem lap_price (r : ℕ → ℕ) (b : ℕ) (a : Item) (hj : 2^J ≤ 3^R) :
    -lg (Roll.turnPrior (lap r b R a)) ≤ 3 + 2*lg (1+(num a.2:ℝ)/2^J) := by
  have hn : lap r b R a * 3^R ≤ num a.2 + 3^R := by
    unfold lap
    exact (Nat.div_mul_le_self _ _).trans
      ((Nat.sub_le _ _).trans (Nat.add_le_add_left (Nat.sub_le _ _) _))
  have hz : (lap r b R a:ℝ) * 3^R ≤ (num a.2:ℝ) + 3^R := by exact_mod_cast hn
  have he : (lap r b R a:ℝ) - 1 ≤ (num a.2:ℝ)/3^R := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hz]
  have hs := he.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg (num a.2))
    (by positivity : 0 < (2:ℝ)^J) (by exact_mod_cast hj))
  have hu : (lap r b R a:ℝ)+1 ≤ 2*(1+(num a.2:ℝ)/2^J) := by
    linarith only [hs,show 0 ≤ (num a.2:ℝ)/2^J by positivity]
  have h := Cash.lg_le (by positivity) hu
  rw [lg_mul (by norm_num) (by positivity),lg_two] at h
  linarith only [h,Roll.turnPrior_price (lap r b R a)]

private theorem level_price (k : ℕ) (hjr : 3^R ≤ 3*2^J) (hr : 605 ≤ R) :
    ((k:ℝ)+level R k)*lg 3 - J ≤ 1.585 + extra 600 (R+595) k := by
  have he := extra_le (m:=600) (l:=R+595) (k:=k) (t:=0)
    (by decide) (by omega : 600 ≤ R+595) (by decide)
  have h1 : ((k+600-(R+595):ℕ):ℝ)*lg 3 ≤ extra 600 (R+595) k := by
    simpa only [Nat.cast_zero,mul_zero,ite_self,add_zero] using he
  have heq : (k:ℝ) + level R k = (R:ℝ) + ((k+600-(R+595):ℕ):ℝ) := by
    exact_mod_cast (by unfold level; omega : k + level R k = R + (k+600-(R+595)))
  have hR := Cash.lg_le (by positivity : 0 < (3:ℝ)^R)
    (by exact_mod_cast hjr : (3:ℝ)^R ≤ 3*2^J)
  rw [lg_mul (by norm_num) (by positivity),lg_pow,lg_pow,lg_two] at hR
  rw [heq]
  linarith only [h1,hR,Cash.lg3_cost]

private theorem quotient (w p c d u : ℝ) (a k j : ℕ)
    (hw : 0 < w) (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (hu : 0 < u) :
    lg (3^k*w*p/c / (1/((j:ℝ)+1)*u*(1/3^a)*(2^j*p/d/c))) =
      lg d + lg w + lg ((j:ℝ)+1) + (-lg u) + (((k:ℝ)+a)*lg 3 - j) := by
  have h1 : lg 1 = 0 := by simp [lg]
  rw [lg_divide (by positivity) (by positivity),
    lg_divide (by positivity) hc,
    lg_mul (by positivity) (by positivity),
    lg_mul (by positivity) (by positivity),
    lg_pow,
    lg_mul (by positivity) (by positivity),
    lg_mul (by positivity) (by positivity),
    lg_mul (by positivity) hu.ne',
    lg_divide (by positivity) (by positivity),
    lg_divide (by positivity) (by positivity),
    lg_divide (by positivity) hc,
    lg_divide (by positivity) hd,
    lg_mul (by positivity) hp.ne',
    lg_pow,lg_pow,lg_two,h1]
  ring

theorem path_price (A : Finset ℕ) (r : ℕ → ℕ) (b : ℕ) {a : Item}
    (h : a.1 ∈ A) (hu : a.1%3 ≠ 0) (hs : sound J a)
    (hj : 2^J ≤ 3^R) (hjr : 3^R ≤ 3*2^J) (hcap : J ≤ 31000)
    (hr : 605 ≤ R) :
    lg (QMass A maskLaw a / ticket A r b J R a) ≤
      lg (Read.den A r a.1 b a.1 a.2) +
      (24 + 2*lg (1+(num a.2:ℝ)/2^J) + extra 600 (R+595) (rank a.2)) := by
  have hA : 0 < (A.card:ℝ) := by
    exact_mod_cast card_pos.mpr (show A.Nonempty from ⟨_,h⟩)
  have hw := div_pos (maskW_pos _ (walk_unit hu hs.1)) (maskW_pos _ hu)
  have hp := maskFlow.product_pos hu hs.1
  have hd := Read.den_pos A r a.1 b hu hs.1
  have ht := Roll.turnPrior_valid.pos (lap r b R a)
  have hW := (Cash.lg_le hw (maskW_div _ _ hu)).trans lg_six
  have hbound : (J:ℝ)+1 ≤ 2^15 := by
    exact_mod_cast (by omega : J+1 ≤ 2^15)
  have hL := Cash.lg_le (by positivity) hbound
  rw [lg_pow,lg_two,Nat.cast_ofNat] at hL
  rw [QMass,maskFlow.path hu hs.1,ticket,Read.amount,quotient _ _ _ _ _ _ _ _ hw hp hA hd ht]
  linarith only [hW,hL,lap_price r b a hj,level_price (rank a.2) hjr hr]

#print axioms path_price
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
