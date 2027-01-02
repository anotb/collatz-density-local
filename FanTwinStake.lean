module
public import FanTwinRecoverDefs
public import FanTwinCubic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A second-moment price for using partial information about the next digit. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan
open Finset
open scoped Classical

set_option maxHeartbeats 1850000


namespace Tide
namespace Twin
open Forecast Look

variable {A : Finset ℕ} {i j x J R : ℕ} {L h fee : ℝ}
local notation "δ" => (1039/100000:ℝ)
def Cubic (h L fee : ℝ) :=
  Bound.Holds (10569/200000+δ^2/(2*L)) (189660991/60000000000) (9379/600000) h fee

theorem stake_cost (r : ℕ → ℕ) {m ρ : ℝ} (hl : 0 < L) (hm : |m| ≤ ρ) :
    sg (digit (r x) i)*m ≤ ρ^2/(2*L) + L * stake r i L m x := by
  have hc : Real.log (Real.cosh (m/L)) ≤ (m/L)^2/2 := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.cosh_pos (m/L))
      (Real.cosh_le_exp_half_sq (m/L))
  have hv : L*((m/L)^2/2) ≤ ρ^2/(2*L) := by
    have hh : m^2 ≤ ρ^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg m) hm 2
    field_simp
    linarith
  rw [stake,mul_sub,mul_div_cancel₀ _ hl.ne']
  linarith only [hv,mul_le_mul_of_nonneg_left hc hl.le]

theorem stake_expected (r : ℕ → ℕ) (i x J : ℕ) {ρ u τ : ℝ}
    (hl : 0 < L) (M : List Bool → ℝ) (hm : ∀ w, |M w| ≤ ρ)
    (ht : |u - mean maskLaw x J M| ≤ τ) :
    sg (digit (r x) i)*u ≤ ρ^2/(2*L) + τ +
       L * mean maskLaw x J (fun w => stake r i L (M w) x) := by
  have hc := expected_mono (t:=J) (x:=x) maskFair
    (f:=fun w => sg (digit (r x) i) * M w)
    (g:=fun w => ρ^2/(2*L) + L * stake r i L (M w) x)
    (fun w _ _ => stake_cost r hl (hm w))
  simp only [expected_mul,expected_add,expected_const maskFair] at hc
  have hu := le_abs_self (sg (digit (r x) i) * (u - mean maskLaw x J M))
  rw [abs_mul,show |sg (digit (r x) i)|=1 by cases digit (r x) i <;> norm_num [sg],one_mul] at hu
  linarith only [hu,ht,hc]

theorem plain_cost (hl : 0 < L) {m ρ : ℝ} (hm : |m| ≤ ρ) :
    m ≤ ρ^2/(2*L) + L/2 := by
  apply (le_abs_self _).trans
  refine hm.trans ?_
  field_simp
  linarith only [sq_nonneg (ρ-L)]

end Twin

end Tide
#print axioms Tide.Twin.stake_expected
#print axioms Tide.Twin.plain_cost
end CollatzLocal.TritCube.Path.Fan
end
end
