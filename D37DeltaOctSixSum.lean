module
public import D37DeltaOctSixCounts
public import D37DeltaOctSixTable
import Mathlib.Tactic.Linarith

/-! Sum the weighted pointwise majorant and price the three possible counts. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
open Real Finset Tilt
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {q c m p n b l h : ℝ} {t : ℕ → ℝ}

theorem total (hf : Valid q c m p n b) (hl : 0 ≤ l)
    (hh : 0 ≤ h) (hh' : h ≤ 0.06) (hq : exp (l/2) = q)
    (ht : ∀ i < 8, |t i| ≤ 1) (hc : (∑ i ∈ range 8, |t i|) ≤ 5) :
    (∑ i ∈ range 8, ((t i-c)^2-0.60)*w l h (t i)) ≤
      5*m+8*b+((up t).card:ℝ)*(p-b)+((down t).card:ℝ)*(n-b) := by
  refine le_trans (sum_le_sum (s := range 8)
    (fun i hi => hf.price hl hh hh' hq (ht i (mem_range.mp hi)))) ?_
  unfold charge up down
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,
    ← sum_filter,sum_const,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    nsmul_eq_mul,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left hc hf.2.1]

theorem Fits1.deliver (hf : Fits1 q c m p n b) (hl : 0 ≤ l)
    (hh : 0 ≤ h) (hh' : h ≤ 0.06) (hq : exp (l/2) = q)
    (ht : ∀ i < 8, |t i| ≤ 1) (hc : (∑ i ∈ range 8, |t i|) ≤ 5)
    (hp : (up t).card = 1) (hn : (down t).card ≤ 4) :
    (∑ i ∈ range 8, ((t i-c)^2-0.60)*w l h (t i)) ≤ 0 := by
  have hw := total hf.1 hl hh hh' hq ht hc
  have hz : ((down t).card:ℝ) ≤ 4 := by exact_mod_cast hn
  have hs := mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hf.1.2.2.1)
  rw [hp,Nat.cast_one] at hw
  linarith only [hw,hs,hf.2]

theorem Fits2.deliver (hf : Fits2 q c m p n b) (hl : 0 ≤ l)
    (hh : 0 ≤ h) (hh' : h ≤ 0.06) (hq : exp (l/2) = q)
    (ht : ∀ i < 8, |t i| ≤ 1) (hc : (∑ i ∈ range 8, |t i|) ≤ 5)
    (hp : (up t).card = 2) (hn : (down t).card ≤ 2) :
    (∑ i ∈ range 8, ((t i-c)^2-0.60)*w l h (t i)) ≤ 0 := by
  have hw := total hf.1 hl hh hh' hq ht hc
  have hz : ((down t).card:ℝ) ≤ 2 := by exact_mod_cast hn
  have hs := mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hf.1.2.2.1)
  rw [hp,Nat.cast_ofNat] at hw
  linarith only [hw,hs,hf.2]

theorem Fits3.deliver (hf : Fits3 q c m p n b) (hl : 0 ≤ l)
    (hh : 0 ≤ h) (hh' : h ≤ 0.06) (hq : exp (l/2) = q)
    (ht : ∀ i < 8, |t i| ≤ 1) (hc : (∑ i ∈ range 8, |t i|) ≤ 5)
    (hp : 3 ≤ (up t).card) (hn : (down t).card ≤ 1) :
    (∑ i ∈ range 8, ((t i-c)^2-0.60)*w l h (t i)) ≤ 0 := by
  have hw := total hf.1 hl hh hh' hq ht hc
  have hz : ((down t).card:ℝ) ≤ 1 := by exact_mod_cast hn
  have hs := mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hf.1.2.2.1)
  have hy : (3:ℝ) ≤ ((up t).card:ℝ) := by exact_mod_cast hp
  linarith only [hw,hs,hf.2.2,mul_le_mul_of_nonpos_right hy (sub_nonpos.mpr hf.2.1)]

#print axioms Fits1.deliver
#print axioms Fits2.deliver
#print axioms Fits3.deliver
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
end
end
