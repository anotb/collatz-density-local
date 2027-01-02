module
public import FanTideScalarLine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A common rational certificate for the charge, including the cubic term. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast

namespace Bound
set_option maxHeartbeats 4800000
section Numeric
variable {K : Type} [Field K]

def lin (s c e h r x : K) := s-h/2+e*x+(c-h/12)*(2*r*x-r^2)
    - h*((4*r^3*x-3*r^4)/30+
          (6*r^5*x-5*r^6)/56+
          (8*r^7*x-7*r^8)/90+
          (10*r^9*x-9*r^10)/132+
          (12*r^11*x-11*r^12)/182+
          (14*r^13*x-13*r^14)/240+
          (16*r^15*x-15*r^16)/306+
          (18*r^17*x-17*r^18)/380)

end Numeric

def Holds (s c e h fee : ℝ) : Prop :=
  ∀ z : ℝ, |z| ≤ 1 → s*z^2+c*z^4+e*|z|^3 ≤ h*entropyBit z + fee

private theorem at_line (s c e h r x : ℝ) (hc : c ≤ h/12) (hh : 0 ≤ h)
    (hr : 0 ≤ r) (hx : 0 ≤ x) :
    s*x^2+c*x^4+e*x^3-h*Scalar.poly (x^2) ≤ x^2 * lin s c e h r x := by
  have a := mul_le_mul_of_nonneg_left (sq_nonneg (x-r)) (sub_nonneg.mpr hc)
  have t (n : ℕ) := mul_le_mul_of_nonneg_left (Scalar.tangent hx hr n) hh
  have u : 0 ≤ lin s c e h r x - (s-h/2+e*x+(c-h/12)*x^2
          - h*(x^4/30+x^6/56+x^8/90+x^10/132+x^12/182+x^14/240+x^16/306+x^18/380)) := by
    unfold lin
    have a3 := t 3
    have a5 := t 5
    have a7 := t 7
    have a9 := t 9
    have a11 := t 11
    have a13 := t 13
    have a15 := t 15
    have a17 := t 17
    norm_num at a3 a5 a7 a9 a11 a13 a15 a17
    linarith only [a,a3,a5,a7,a9,a11,a13,a15,a17]
  unfold Scalar.poly
  linarith only [mul_nonneg (sq_nonneg x) u]


private theorem scaled (x a b fee : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 < b)
    (hfee : 4*a^3 ≤ 27*b^2*fee) :
    x^2*(a-b*x) ≤ fee := by
  have h1 : 0 ≤ (2*a-3*b*x)^2 * (a+3*b*x) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 27*b^2 by positivity)
  linarith only [h1,hfee]

theorem sound {s c e h r a b fee : ℝ} (hc : c ≤ h/12) (hh : 0 ≤ h) (hr : 0 ≤ r)
    (ha : 0 ≤ a) (hb : 0 < b)
    (h0 : lin s c e h r 0 ≤ a) (h1 : lin s c e h r 1 ≤ a-b)
    (hfee : 4*a^3 ≤ 27*b^2*fee) : Holds s c e h fee := by
  intro z hz
  have hx := abs_nonneg z
  have ht : lin s c e h r |z| ≤ a-b*|z| := by
    have he : lin s c e h r |z| =
        (1-|z|) * lin s c e h r 0 + |z| * lin s c e h r 1 := by unfold lin;ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hz),
      mul_le_mul_of_nonneg_left h1 hx]
  have hq := (at_line s c e h r |z| hc hh hr hx).trans
    ((mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans (scaled _ a b fee hx ha hb hfee))
  rw [sq_abs,Even.pow_abs (by decide : Even 4)] at hq
  linarith only [hq, mul_le_mul_of_nonneg_left (Scalar.entropy_lower hz) hh]

def check (s c e h fee r a b : ℚ) : Bool :=
  decide (c ≤ h/12 ∧ 0 ≤ h ∧ 0 ≤ r ∧ 0 ≤ a ∧ 0 < b ∧
    lin s c e h r 0 ≤ a ∧ lin s c e h r 1 ≤ a-b ∧ 4*a^3 ≤ 27*b^2*fee)

theorem certified {s c e h fee r a b : ℚ} (ok : check s c e h fee r a b = true) :
    Holds s c e h fee := by
  unfold check at ok
  obtain ⟨hc,hh,hr,ha,hb,h0,h1,hf⟩ := of_decide_eq_true ok
  have z := (Rat.cast_le (K:=ℝ)).mpr h0
  have o := (Rat.cast_le (K:=ℝ)).mpr h1
  have w := (Rat.cast_le (K:=ℝ)).mpr hf
  have q := (Rat.cast_le (K:=ℝ)).mpr hc
  unfold lin at z o
  push_cast at z o w q
  exact sound (r:=r) (a:=a) (b:=b) q (by exact_mod_cast hh)
    (by exact_mod_cast hr) (by exact_mod_cast ha) (by exact_mod_cast hb) z o w
end Bound

end Twin

end Tide
#print axioms Tide.Twin.Bound.certified
end CollatzLocal.TritCube.Path.Fan
end
end
