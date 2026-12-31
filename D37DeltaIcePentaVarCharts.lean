module
public import D37DeltaIcePentaType
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two homogeneous charts splitting at y = 3x. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta.Polynomial
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

abbrev Pos {R : Type} [CommRing R] [LE R] (p q r s t u v : R) : Prop :=
  0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ 0 ≤ v

def value (p q r s t u v x y : ℝ) :=
  p*x^6 + q*x^5*y + r*x^4*y^2 + s*x^3*y^3 + t*x^2*y^4 + u*x*y^5 + v*y^6

variable {p q r s t u v x y : ℝ}

private theorem nonneg (h : Pos p q r s t u v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ value p q r s t u v x y := by
  rcases h with ⟨hp,hq,hr,hs,ht,hu,hv⟩
  unfold value
  positivity

abbrev low {R : Type} [CommRing R] [LE R] (p q r s t u v : R) : Prop :=
  Pos (p + q + r + s + t + u + v)
      (6*p + 8*q + 10*r + 12*s + 14*t + 16*u + 18*v)
      (15*p + 25*q + 39*r + 57*s + 79*t + 105*u + 135*v)
      (20*p + 40*q + 76*r + 136*s + 228*t + 360*u + 540*v)
      (15*p + 35*q + 79*r + 171*s + 351*t + 675*u + 1215*v)
      (6*p + 16*q + 42*r + 108*s + 270*t + 648*u + 1458*v)
      (p + 3*q + 9*r + 27*s + 81*t + 243*u + 729*v)

private theorem low_value (h : low p q r s t u v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ value p q r s t u v (x+y) (x+3*y) := by
  unfold low at h
  exact (nonneg h hx hy).trans_eq (by unfold value; ring)

abbrev high {R : Type} [CommRing R] [LE R] (p q r s t u v : R) : Prop :=
  Pos (p + 3*q + 9*r + 27*s + 81*t + 243*u + 729*v)
      (q + 6*r + 27*s + 108*t + 405*u + 1458*v)
      (r + 9*s + 54*t + 270*u + 1215*v)
      (s + 12*t + 90*u + 540*v)
      (t + 15*u + 135*v)
      (u + 18*v)
      (v)

private theorem high_value (h : high p q r s t u v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ value p q r s t u v (x) (3*x+y) := by
  unfold high at h
  exact (nonneg h hx hy).trans_eq (by unfold value; ring)

abbrev Charts {R : Type} [CommRing R] [LE R] (p q r s t u v : R) : Prop :=
  low p q r s t u v ∧ high p q r s t u v

theorem on_cone (h : Charts p q r s t u v) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ value p q r s t u v x y := by
  rcases le_total y (3*x) with e|e
  · have f := low_value h.1 (show 0 ≤ (3*x-y)/2 by linarith only [e])
      (show 0 ≤ (y-x)/2 by linarith only [hxy])
    rw [show (3*x-y)/2+(y-x)/2=x by ring,show (3*x-y)/2+3*((y-x)/2)=y by ring] at f
    exact f
  have f := high_value h.2 hx (sub_nonneg.mpr e)
  rwa [show 3*x+(y-3*x)=y by ring] at f

#print axioms on_cone
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta.Polynomial
end
end
