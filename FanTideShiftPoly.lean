module
public import FanQuart
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial comparisons for the marked change of displacement scale.
Use homogeneous coordinates on each short interval to certify positivity. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.Tide.Scale
set_option maxHeartbeats 4000000

private def poly (a b u w : ℝ) : ℝ :=
  36 * 0.6931^4 * w^4 * u^4 * (a*w-b*u)^4 - (3*w^4-2*u^4)^3

private theorem on_interval (a b l h : ℝ) (hl : l < h)
    (bound : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ poly a b (l*x+h*y) (x+y))
    (z : ℝ) (hz : l ≤ z) (hz' : z ≤ h) :
    (3-2*z^4)^3 ≤ 36 * 0.6931^4 * z^4 * (a-b*z)^4 := by
  have ht := bound (h-z) (z-l) (sub_nonneg.mpr hz') (sub_nonneg.mpr hz)
  rw [show l*(h-z)+h*(z-l) = (h-l)*z by ring,show h-z+(z-l) = h-l by ring] at ht
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ (pow_pos (sub_pos.mpr hl) 12)
  convert ht using 1
  unfold poly
  ring

theorem poly_low (z : ℝ) (hz : 1 ≤ z) (hz' : z ≤ 1.107) :
    (3-2*z^4)^3 ≤ 36 * 0.6931^4 * z^4 * (4.590-4*z)^4 := by
  refine on_interval _ _ 1 1.107 (by norm_num) ?_ z hz hz'
  intro x y hx hy
  unfold poly
  ring_nf
  positivity

theorem poly_high (z : ℝ) (hz : 1 ≤ z) (hz' : z ≤ 1.107) :
    (3-2*z^4)^3 ≤ 36 * 0.6931^4 * z^4 * (6.4205-5.75*z)^4 := by
  rcases le_total z 1.08 with h|h
  · refine on_interval _ _ 1 1.08 (by norm_num) ?_ z hz h
    intro x y hx hy
    unfold poly
    ring_nf
    positivity
  · refine on_interval _ _ 1.08 1.107 (by norm_num) ?_ z h hz'
    intro x y hx hy
    unfold poly
    ring_nf
    positivity

#print axioms poly_low
#print axioms poly_high
end CollatzLocal.TritCube.Path.Fan.Tide.Scale
end
end
