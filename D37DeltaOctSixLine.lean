module
public import D37DeltaOctVarScalar
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A quadratic certificate for an interval of normalized labels. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
open Real Tilt
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def mix (a b v : ℝ) := (1-v)*a+v*b

def Quad (x y z : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ z ∧ (0 ≤ y ∨ y^2 ≤ x*z)

/-- The triple is the degree-two Bernstein representation of the margin. -/
def Line (a b c m k g h : ℝ) : Prop :=
  Quad ((m*a+k)*g+0.60-(a-c)^2)
    (((m*a+k)*h+(m*b+k)*g)/2+0.60-(a-c)*(b-c))
    ((m*b+k)*h+0.60-(b-c)^2)

variable {x y z a b c m k g h l t r v : ℝ}

private theorem Quad.nonneg (hq : Quad x y z) (hu : 0 ≤ a) (hv : 0 ≤ b) :
    0 ≤ x*a^2+2*y*a*b+z*b^2 := by
  obtain ⟨hx,hz,hD⟩ := hq
  rcases hD with hy | hy
  · positivity
  rcases hx.eq_or_lt with h | h
  · have he : y = 0 := by
      rw [← h,zero_mul] at hy
      exact sq_eq_zero_iff.mp (le_antisymm hy (sq_nonneg y))
    rw [he]
    positivity
  apply nonneg_of_mul_nonneg_right _ h
  linarith only [sq_nonneg (x*a+y*b),
    mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg b)]

theorem Line.eval (hL : Line a b c m k g h)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    (mix a b v-c)^2-0.60 ≤ (m*mix a b v+k)*mix g h v := by
  unfold Line at hL
  have hw := hL.nonneg (sub_nonneg.mpr hv') hv
  unfold mix
  linarith only [hw]

def invW (l t x : ℝ) := exp (-(l*x-t*x^2))

private theorem secant (ht : 0 ≤ t) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : invW l t a ≤ g) (hb : invW l t b ≤ h) :
    invW l t (mix a b v) ≤ mix g h v := by
  have hu := sub_nonneg.mpr hv'
  have hf := convexOn_exp.2 (Set.mem_univ (-(l*a-t*a^2)))
    (Set.mem_univ (-(l*b-t*b^2))) hu hv (show 1-v+v = 1 by ring)
  simp only [smul_eq_mul] at hf
  unfold mix invW
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ha hu)
    (mul_le_mul_of_nonneg_left hb hv))
  apply le_trans _ hf
  apply Real.exp_le_exp.mpr
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg ht hu) hv) (sq_nonneg (a-b))]

theorem segment (ht : 0 ≤ t) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hx : x = mix a b v)
    (hp : 0 ≤ m*x+k → (x-c)^2-0.60 ≤ (m*x+k)*invW l t x)
    (ha : invW l t a ≤ g) (hb : invW l t b ≤ h)
    (hL : Line a b c m k g h) :
    ((x-c)^2-0.60)*w l t x ≤ m*x+k := by
  unfold w
  rw [← le_div_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg]
  rcases le_total 0 (m*x+k) with hu | hu
  · exact hp hu
  rw [hx] at hu ⊢
  exact (hL.eval hv hv').trans (mul_le_mul_of_nonpos_left (secant ht hv hv' ha hb) hu)

theorem inner (hc : |c| ≤ 1/4) (hx : |x| ≤ 1/2)
    (hp : 0 ≤ m*x+k) :
    (x-c)^2-0.60 ≤ (m*x+k)*invW l t x := by
  apply le_trans _ (mul_nonneg hp (exp_pos _).le)
  have hb := pow_le_pow_left₀ (abs_nonneg (x-c))
    ((abs_sub x c).trans (add_le_add hx hc)) 2
  rw [sq_abs] at hb
  linarith only [hb]

theorem outer {p q : ℝ} (hL : Line a b c m k p q)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hx : x = mix a b v)
    (he : mix p q v ≤ invW l t x) (hp : 0 ≤ m*x+k) :
    (x-c)^2-0.60 ≤ (m*x+k)*invW l t x := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he hp)
  rw [hx]
  exact hL.eval hv hv'

#print axioms segment
#print axioms inner
#print axioms outer
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Oct.Six
end
end
