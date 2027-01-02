module
public import FanGaleScalar
import all FanTideTaylor
import all FanTideLiftCharge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A lower bound for the price at an intermediate step. The binary
prefix projection recovers the positive part of the linear term. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Gale
open Finset Forecast
set_option maxHeartbeats 1800000

private theorem sq_small {u : ℝ} (hu : |u| ≤ 1/2) : u^2 ≤ 1/4 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at h
  linarith only [h]

/-- Split the logarithm at (1+u)(1-u). The quartic upper bound on
log(1-u) absorbs the error in the lower bound on log(1-u²). -/
private theorem log_floor {u : ℝ} (hu : |u| ≤ 1/2) :
    u-u^2 ≤ Real.log (1+u) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have ha : 0 < 1+u := by linarith
  have hb : 0 < 1-u := by linarith
  have hc : 0 < 1-u^2 := by linarith only [sq_small hu]
  have hv : (1-u^2)⁻¹ ≤ 4/3 :=
    (inv_le_iff_one_le_mul₀ hc).mpr (by linarith only [sq_small hu])
  have h := Real.one_sub_inv_le_log_of_pos hc
  have ht : Real.log (1-u^2) = Real.log (1+u) + Real.log (1-u) := by
    rw [← Real.log_mul ha.ne' hb.ne',show (1+u)*(1-u) = 1-u^2 by ring]
  rw [ht] at h
  have hq := log_quartic (u:=-u) (by rwa [abs_neg])
  rw [← sub_eq_add_neg] at hq
  linarith only [h,hq,mul_inv_cancel₀ hc.ne',
    mul_le_mul_of_nonneg_left hv (sq_nonneg u),
    mul_le_mul_of_nonneg_right hl (sq_nonneg u),sq_nonneg (u^2)]

private theorem price_floor {v : ℝ} (hv : |v| ≤ 1) (j x : ℕ) (hx : x%3 ≠ 0) :
    moment 1 j x*v - v^2/4 ≤ price v j x := by
  have hs := transfer v (v^2/4) (-v) 0 0 0 1 (by
    intro z hz
    linarith only [log_floor (arg_bound hv hz),
      mul_le_mul_of_nonneg_right (sq_small hz) (sq_nonneg v)]) j x hx
  linarith only [hs]

theorem charge_floor {A : Finset ℕ} {j : ℕ} (hA : A.Nonempty) (r : ℕ → ℕ) (i : ℕ)
    (hx : ∀ x ∈ A, x%3 ≠ 0)
    (hb : ∀ x ∈ A, Box j x (141/1000) (-6011/50000) (-12753/100000)
      (2251/100000) (-159/12500)) :
    -(15/100:ℝ) ≤ charge A r i j := by
  let s := fun x => Read.signedBias A r x i
  let z := fun x => bias A r i (r x % 2^i)
  let m : ℝ := 65305/500000
  have hh : avg A (fun x => m*s x - m*(z x)^2 - 15/100) ≤ charge A r i j := by
    apply avg_mono
    intro x h
    have hs : |s x| ≤ 1 := Read.signedBias_abs _ _ _ _
    have he : (s x)^2 = (z x)^2 := by
      rw [← sq_abs,show |s x| = |z x| from sign_abs A r x i,sq_abs]
    have hs2 : (s x)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hp : |moment 1 j x - m| ≤ 1039/100000 := by
      unfold m
      exact abs_le.mpr ⟨by linarith only [(hb x h).nfirst],by linarith only [(hb x h).first]⟩
    have he' : |(moment 1 j x - m)*s x| ≤ 1039/100000 := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul hp hs (abs_nonneg _) (by norm_num)
    change m*s x - m*(z x)^2 - 15/100 ≤ price (s x) j x
    refine le_trans ?_ (price_floor hs j x (hx x h))
    have hw := (abs_le.mp he').1
    unfold m at hw ⊢
    linarith only [hw,he,hs2]
  simp only [s,z,avg_sub,avg_mul,avg_const hA,avg_signed_sq,sub_self,zero_sub] at hh
  exact hh

#print axioms charge_floor
end CollatzLocal.TritCube.Path.Fan.Tide.Gale
end
end
