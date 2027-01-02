module
public import FanTwinBounds
public import FanGroup
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Averaging the two possible low digits exchanges the forecasts with exactly the same weight. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

namespace Local
local notation "δ" => (1039/100000:ℝ)
local notation "ε" => (733/100000:ℝ)
local notation "g" => (14/1000:ℝ)

def rad (a y v : ℝ) := (1-a)*δ*|y| + a*ε*max |y| |v|
def varPay (a y v : ℝ) := δ^2 * ((1-a)*y^2+a*(y^2+v^2)/2)
def gain (a y v s : ℝ) := 5746/100000*a*s*y -
    (82/100)*(342/10000)*a^2*(y^2+v^2)
def target (u y : ℝ) := g*y^2 - g/3*|u|^3 - (2*g/3)*|y|^3

theorem rad_small {a y v : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hy : |y| ≤ 1) (hv : |v| ≤ 1) : rad a y v ≤ δ := by
  unfold rad
  linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left (max_le hy hv) ha,ha]

theorem rad_sq {a : ℝ} (y v : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    rad a y v ^ 2 ≤ varPay a y v := by
  have h : max |y| |v| ^ 2 ≤ y^2 + v^2 := by
    rcases max_choice |y| |v| with hm | hm <;> rw [hm,sq_abs] <;> nlinarith [sq_nonneg y,sq_nonneg v]

  have hp : (ε * max |y| |v|)^2 ≤ δ^2*(y^2+v^2)/2 := by
    linarith only [h,sq_nonneg y,sq_nonneg v]
  let u := δ*|y|
  let w := ε*max |y| |v|
  have he : ((1-a)*u+a*w)^2 ≤ (1-a)*u^2+a*w^2 := by
    linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) (sq_nonneg (u-w))]
  have hu : u^2 = δ^2*y^2 := by unfold u;rw [mul_pow,sq_abs]
  rw [hu] at he
  rw [rad,varPay,mul_assoc (1-a),mul_assoc a]
  change ((1-a)*u + a*w)^2 ≤ _
  have hw : w^2 ≤ δ^2*(y^2+v^2)/2 := hp
  linarith only [he,mul_le_mul_of_nonneg_left hw ha]

def coeff (u : ℝ) (d : Bool) := 2/5*(1-sg d*u)

theorem var_avg (u : ℝ) (y : Bool → ℝ) :
    expBit u (fun d => varPay (coeff u d) (y d) (y (!d))) =
    δ^2 * expBit u (fun d => y d ^ 2) := by
  norm_num [varPay,expBit,probBit,sg,coeff]
  ring

private theorem young (u y : ℝ) :
    target u y ≤ g*(1-|u|)*y^2 := by
  have ha : 0 ≤ (|u|-|y|)^2 * (|u|+2*|y|) := by positivity
  have he : |y|^2 = y^2 := sq_abs y
  unfold target
  linarith only [ha,congrArg (fun v => |u| * v) he]


private theorem half (u y : ℝ) (hu : |u| ≤ 1) (d : Bool) :
    probBit u d * target u y ≤ g*(1-u^2)*y^2/2 := by
  have hd : -1 ≤ sg d*u ∧ sg d*u ≤ |u| := by
    cases d <;> norm_num [sg] <;> constructor <;> linarith [le_abs_self u,neg_le_abs u]
  unfold probBit
  apply le_trans (mul_le_mul_of_nonneg_left (young u y) (by linarith : 0 ≤ (1+sg d*u)/2))
  have hp := mul_le_mul_of_nonneg_right hd.2 (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg y))
  linarith only [hp,congrArg (fun t => t*y^2) (sq_abs u)]

theorem gain_avg (u : ℝ) (y : Bool → ℝ) (hu : |u| ≤ 1) :
    expBit u (fun d => target u (y d)) ≤
    expBit u (fun d => expBit (y d) (fun b => gain (coeff u d) (y d) (y (!d)) (sg b))) := by
  refine (add_le_add (half u (y false) hu false) (half u (y true) hu true)).trans ?_
  have hn : 0 ≤ 1-u^2 := by
    obtain ⟨ha,hb⟩ := abs_le.mp hu
    nlinarith only [ha,hb]
  have hs := mul_nonneg hn (add_nonneg (sq_nonneg (y false)) (sq_nonneg (y true)))
  norm_num [gain,coeff,expBit,probBit,sg]
  linarith only [hs]

end Local

end Twin

end Tide
#print axioms Tide.Twin.Local.rad_sq
#print axioms Tide.Twin.Local.gain_avg
#print axioms Tide.Twin.Local.var_avg
end CollatzLocal.TritCube.Path.Fan
end
end
