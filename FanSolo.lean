module
public import FanSoloSquare
public import FanSigns
public import FanChainDefs

/-!
# Conditional binary log price

The mark frequencies u(false) and u(true) need not agree. The unperturbed
average is the entropy of the contracted bias. The square of the
logarithmic gap is bounded by that of the source bias in entropy units,
so the quadratic penalty requires only the factor ρ².
-/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Solo
open Finset CurveAux
set_option maxHeartbeats 1800000
variable {ρ x z p h δ : ℝ}

open Look (expBit probBit sg)
open Forecast (entropyBit)

def price (ρ z : ℝ) (d e : Bool) : ℝ := Real.log (1+sg d*sg e*ρ*z)

def letter (ρ z u : ℝ) (d : Bool) : ℝ :=
  (1-u)*price ρ z d false + u*price ρ z d true

theorem letter_eq (hp : ρ = 1-2*p) (z : ℝ) (d : Bool) :
    letter ρ z p d = expBit ρ (price ρ z d) := by
  unfold letter expBit probBit
  rw [show p = (1-ρ)/2 by linarith]
  norm_num [sg]
  ring

theorem ideal (hp : ρ = 1-2*p) (z : ℝ) :
    expBit z (letter ρ z p) = entropyBit (ρ*z) := by
  rw [show p = (1-ρ)/2 by linarith]
  norm_num [expBit,probBit,sg,letter,price,entropyBit,sub_eq_add_neg]
  ring

theorem price_gap (ρ z : ℝ) (d : Bool) :
    |price ρ z d true - price ρ z d false| = 2*|dG (ρ*z)| := by
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),← abs_mul,dG,mul_div_cancel₀ _ (by norm_num)]
  cases d
  · rw [abs_sub_comm]
    norm_num [price,sg,sub_eq_add_neg]
  · norm_num [price,sg,sub_eq_add_neg]

theorem early_gap (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (hz : -1 ≤ z ∧ z ≤ 1) (d : Bool) :
    |price ρ z d true - price ρ z d false| ≤ 2.20*ρ := by
  rw [price_gap]
  linarith only [gap_small hρ hρ' hz]

theorem letter_le {u : ℝ} (ρ z : ℝ) (d : Bool) (hu : |u-p| ≤ δ) :
    letter ρ z u d ≤ letter ρ z p d + δ * (2*|dG (ρ*z)|) := by
  have he : letter ρ z u d = letter ρ z p d +
      (u-p)*(price ρ z d true - price ρ z d false) := by
    unfold letter
    ring
  rw [he]
  apply add_le_add_right
  apply le_of_abs_le
  rw [abs_mul,price_gap]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

theorem average_le {u : Bool → ℝ} (hp : ρ = 1-2*p) (hz : -1 ≤ z ∧ z ≤ 1)
    (hu : ∀ d, |u d-p| ≤ δ) :
    expBit z (fun d => letter ρ z (u d) d) ≤ entropyBit (ρ*z) + δ * (2*|dG (ρ*z)|) := by
  have h0 : 0 ≤ probBit z false := by norm_num [probBit,sg]; linarith [hz.1]
  have h1 : 0 ≤ probBit z true := by norm_num [probBit,sg]; linarith [hz.2]
  have h := add_le_add (mul_le_mul_of_nonneg_left (letter_le ρ z false (hu false)) h0)
    (mul_le_mul_of_nonneg_left (letter_le ρ z true (hu true)) h1)
  refine h.trans_eq ?_
  rw [← ideal hp z]
  norm_num [expBit,probBit,sg]
  ring

theorem early {u : Bool → ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hp : ρ = 1-2*p) (hz : -1 ≤ z ∧ z ≤ 1) (hu : ∀ d, |u d-p| ≤ δ) :
    expBit z (fun d => letter ρ z (u d) d) ≤
      ρ^2 * entropyBit z + δ * (2.20*ρ) := by
  refine (average_le hp hz hu).trans (add_le_add (contract hρ hρ' hz) ?_)
  apply mul_le_mul_of_nonneg_left _ ((abs_nonneg _).trans (hu false))
  linarith only [gap_small hρ hρ' hz]

theorem quadratic (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (hz : -1 ≤ z ∧ z ≤ 1) (hh : 0 < h)
    (δ : ℝ) :
    δ * (2*|dG (ρ*z)|) ≤ h * entropyBit z + (2*δ^2/h)*ρ^2 := by
  rcases hρ.eq_or_lt with he|hr
  · rw [← he]
    simpa [dG] using mul_nonneg hh.le (Forecast.entropyBit_nonneg hz)
  have hg := gap_square hr.le hρ' hz
  change (dG (ρ*z))^2/2 ≤ ρ^2 * entropyBit z at hg
  rw [← sq_abs] at hg
  have hs := mul_le_mul_of_nonneg_left hg (sq_nonneg h)
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [mul_add,← mul_assoc h (2*δ^2/h), mul_div_cancel₀ _ hh.ne']
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  linarith only [hs,sq_nonneg (h*|dG (ρ*z)| - 2*δ*ρ^2)]

theorem late {u : Bool → ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hp : ρ = 1-2*p) (hz : -1 ≤ z ∧ z ≤ 1) (hu : ∀ d, |u d-p| ≤ δ) (hh : 0 < h) :
    expBit z (fun d => letter ρ z (u d) d) ≤
      (ρ^2+h) * entropyBit z + (2*δ^2/h)*ρ^2 := by
  have hc : entropyBit (ρ*z) ≤ ρ^2 * entropyBit z := contract hρ hρ' hz
  linarith only [average_le hp hz hu,hc,quadratic hρ hρ' hz hh δ]

theorem late_relaxed {u : Bool → ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hp : ρ = 1-2*p) (hz : -1 ≤ z ∧ z ≤ 1) (hu : ∀ d, |u d-p| ≤ δ) (hh : 0 < h) :
    expBit z (fun d => letter ρ z (u d) d) ≤
      (ρ^2+h) * entropyBit z + (2*δ^2/h)*(ρ/(1-ρ^2))^2 := by
  refine (late hρ hρ' hp hz hu hh).trans (add_le_add_right ?_ _)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ ?_ _) (by positivity)
  rw [le_div_iff₀ (by nlinarith : 0 < 1-ρ^2)]
  exact mul_le_of_le_one_right hρ (sub_le_self _ (sq_nonneg ρ))

#print axioms ideal
#print axioms early
#print axioms late
#print axioms late_relaxed
end CollatzLocal.TritCube.Path.Fan.Solo
end
end
