module
public import FanTideGroupRate
public import FanTideLiftCharge
public import FanTideTruncate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide
open Finset Forecast
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {A : Finset ℕ} {l t J K R i : ℕ} {h L fee prob C : ℝ}

private theorem warm_holds (hs : Scalar.Holds (13369/200000) (189660991/60000000000)
      (979/600000) (1039/100000) h L fee) :
    Scalar.Holds ((141/1000-(-6011/50000)+(-12753/100000))/2)
      ((2251/100000-(-159/12500)-(-12753/100000)^2)/6)
      ((2251/100000+(-159/12500))/6) ((141/1000+(-6011/50000))/2) h L fee := by
  norm_num
  exact hs

theorem group_plain (J K : ℕ) (h fee C : ℝ)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%3 ≠ 0)
    (warm : ∀ j x : ℕ, 71 ≤ j → x%3 ≠ 0 →
      Box j x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500))
    (hs : Scalar.Holds (13369/200000) (189660991/60000000000)
      (979/600000) (1039/100000) h 0 fee)
    (hj : 73 ≤ J) (hjk : J ≤ K) (hk : K ≤ t)
    (prev : (∑ i ∈ Ico (t+1-J) t, charge A (code l t) i (t-1-i)) ≤
      h * (∑ i ∈ Ico (t+1-J) t, bits A (code l t) i) + C) :
    (∑ i ∈ Ico (t-K) t, charge A (code l t) i (t-1-i)) ≤
      h * (∑ i ∈ Ico (t-K) t, bits A (code l t) i) + (C+((K-J+1:ℕ):ℝ)*fee) := by
  have step (i : ℕ) (hi : i ∈ Ico (t-K) (t+1-J)) :
      charge A (code l t) i (t-1-i) ≤ h * bits A (code l t) i + fee := by
    obtain ⟨_,hib⟩ := mem_Ico.mp hi
    have he : 71 ≤ t-1-i := by omega
    exact charge_plain hA _ hx (fun x hx' => warm _ x he (hx _ hx'))
      (by norm_num) (warm_holds hs)
  have bd := sum_le_sum step
  rw [sum_add_distrib,← mul_sum,sum_const,Nat.card_Ico,nsmul_eq_mul,
    show t+1-J-(t-K) = K-J+1 by omega] at bd
  rw [← sum_Ico_consecutive (fun i => charge A (code l t) i (t-1-i))
        (by omega : t-K ≤ t+1-J) (by omega : t+1-J ≤ t),
      ← sum_Ico_consecutive (bits A (code l t))
        (by omega : t-K ≤ t+1-J) (by omega : t+1-J ≤ t)]
  linarith only [prev,bd]

/-- A single observed group extends the previous bound. The extra slope
pays for all bits from the start of this group through the last bit. -/
theorem group (J K R : ℕ) (h L fee prob C : ℝ)
    (hA : A.Nonempty) (hx : ∀ x ∈ A, x%3 ≠ 0)
    (inj : ∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y) (ht : 3^l ≤ 2^t)
    (warm : ∀ j x : ℕ, 71 ≤ j → x%3 ≠ 0 →
      Box j x (141/1000) (-6011/50000) (-12753/100000) (2251/100000) (-159/12500))
    (hs : Scalar.Holds (13369/200000) (189660991/60000000000)
      (979/600000) (1039/100000) h L fee)
    (hL : 0 ≤ L) (hj : 73 ≤ J) (hjk : J ≤ K) (hk : K ≤ t)
    (hr : 77 ≤ R) (hrl : R ≤ l) (hw : 128*3^R ≤ 2^(J-1))
    (hp : (1009290063/1000000000:ℝ)^(K-71)*(1159748718/1000000000) ≤
      prob*(329/320:ℝ)^(R-77))
    (prev : (∑ i ∈ Ico (t+1-J) t, charge A (code l t) i (t-1-i)) ≤
      h * (∑ i ∈ Ico (t+1-J) t, bits A (code l t) i) + C) :
    (∑ i ∈ Ico (t-K) t, charge A (code l t) i (t-1-i)) ≤
      (h+L) * (∑ i ∈ Ico (t-K) t, bits A (code l t) i) +
        (C+((K-J+1:ℕ):ℝ)*fee+109*(1039/100000)*prob+L/128) := by
  have hb : ∀ y : ℕ, y%3 ≠ 0 →
      |moment 1 71 y - (141/1000-(-6011/50000))/2| ≤ 1039/100000 := by
    intro y hy
    have box := warm 71 y le_rfl hy
    exact abs_le.mpr ⟨by linarith only [box.nfirst],by linarith only [box.first]⟩
  have step (i : ℕ) (hi : i ∈ Ico (t-K) (t+1-J)) :
      charge A (code l t) i (t-1-i) ≤
      h * bits A (code l t) i + L * observedBits A (code l t) R i + fee +
        1039/100000 * groupTail R (t-1-i) := by
    obtain ⟨_,hib⟩ := mem_Ico.mp hi
    have he : 71 ≤ t-1-i := by omega
    obtain ⟨M,hM⟩ := truncate he (by omega : 77+(R-77) ≤ R) hb
      (groupTail_rank R (t-1-i))
    refine charge_le hA _ hx (fun x hx' => warm _ x he (hx _ hx'))
      (by norm_num) (warm_holds hs) M
      (mul_nonneg (by norm_num) (groupTail_nonneg _ _)) ?_
    intro x hx'
    rw [show ((141:ℝ)/1000+(-6011/50000))/2 = 1039/100000 by norm_num]
    exact hM x (hx x hx')
  have bd := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_const,Nat.card_Ico,nsmul_eq_mul,show t+1-J-(t-K) = K-J+1 by omega] at bd
  have obs := mul_le_mul_of_nonneg_left (group_gap hA inj ht hj hjk hk hrl hw) hL
  have err := mul_le_mul_of_nonneg_left (groupTail_sum hj hjk hk hp)
    (by norm_num : (0:ℝ) ≤ 1039/100000)
  rw [← sum_Ico_consecutive (bits A (code l t))
    (by omega : t-K ≤ t+1-J) (by omega : t+1-J ≤ t)] at obs
  rw [← sum_Ico_consecutive (fun i => charge A (code l t) i (t-1-i))
        (by omega : t-K ≤ t+1-J) (by omega : t+1-J ≤ t),
      ← sum_Ico_consecutive (bits A (code l t))
        (by omega : t-K ≤ t+1-J) (by omega : t+1-J ≤ t)]
  linarith only [prev,bd,obs,err]

#print axioms group_plain
#print axioms group
end CollatzLocal.TritCube.Path.Fan.Tide
end
end
