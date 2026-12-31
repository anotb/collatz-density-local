module
public import D37DeltaQuadType
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positivity on the cone 0 ≤ x ≤ y. Split y/x at 2 and 5/2, except
for the coefficient of the tilt increment where one chart suffices.
Each linear substitution preserves the degree-six homogeneous form. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Polynomial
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
      (6*p + 7*q + 8*r + 9*s + 10*t + 11*u + 12*v)
      (15*p + 20*q + 26*r + 33*s + 41*t + 50*u + 60*v)
      (20*p + 30*q + 44*r + 63*s + 88*t + 120*u + 160*v)
      (15*p + 25*q + 41*r + 66*s + 104*t + 160*u + 240*v)
      (6*p + 11*q + 20*r + 36*s + 64*t + 112*u + 192*v)
      (p + 2*q + 4*r + 8*s + 16*t + 32*u + 64*v)

private theorem low_value (h : low p q r s t u v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ value p q r s t u v (x + y) (x + 2*y) := by
  unfold low at h
  exact (nonneg h hx hy).trans_eq (by unfold value; ring)

abbrev mid {R : Type} [CommRing R] [LE R] (p q r s t u v : R) : Prop :=
  Pos (p + 2*q + 4*r + 8*s + 16*t + 32*u + 64*v)
      (12*p + 25*q + 52*r + 108*s + 224*t + 464*u + 960*v)
      (60*p + 130*q + 281*r + 606*s + 1304*t + 2800*u + 6000*v)
      (160*p + 360*q + 808*r + 1809*s + 4040*t + 9000*u + 20000*v)
      (240*p + 560*q + 1304*r + 3030*s + 7025*t + 16250*u + 37500*v)
      (192*p + 464*q + 1120*r + 2700*s + 6500*t + 15625*u + 37500*v)
      (64*p + 160*q + 400*r + 1000*s + 2500*t + 6250*u + 15625*v)

private theorem mid_value (h : mid p q r s t u v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ value p q r s t u v (x + 2*y) (2*x + 5*y) := by
  unfold mid at h
  exact (nonneg h hx hy).trans_eq (by unfold value; ring)

abbrev high {R : Type} [CommRing R] [LE R] (p q r s t u v : R) : Prop :=
  Pos (64*p + 160*q + 400*r + 1000*s + 2500*t + 6250*u + 15625*v)
      (32*q + 160*r + 600*s + 2000*t + 6250*u + 18750*v)
      (16*r + 120*s + 600*t + 2500*u + 9375*v)
      (8*s + 80*t + 500*u + 2500*v)
      (4*t + 50*u + 375*v)
      (2*u + 30*v)
      (v)

private theorem high_value (h : high p q r s t u v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ value p q r s t u v (2*x) (5*x + y) := by
  unfold high at h
  exact (nonneg h hx hy).trans_eq (by unfold value; ring)

abbrev rise {R : Type} [CommRing R] [LE R] (p q r s t u v : R) : Prop :=
  Pos (p + q + r + s + t + u + v)
      (q + 2*r + 3*s + 4*t + 5*u + 6*v)
      (r + 3*s + 6*t + 10*u + 15*v)
      (s + 4*t + 10*u + 20*v)
      (t + 5*u + 15*v)
      (u + 6*v)
      (v)

private theorem rise_value (h : rise p q r s t u v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ value p q r s t u v (x) (x + y) := by
  unfold rise at h
  exact (nonneg h hx hy).trans_eq (by unfold value; ring)

abbrev Charts {R : Type} [CommRing R] [LE R] (p q r s t u v : R) : Prop :=
  low p q r s t u v ∧ mid p q r s t u v ∧ high p q r s t u v

theorem on_cone (h : Charts p q r s t u v) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ value p q r s t u v x y := by
  rcases h with ⟨h₀,h₁,h₂⟩
  rcases le_total y (2*x) with ha|ha
  · have e := low_value h₀ (sub_nonneg.mpr ha) (sub_nonneg.mpr hxy)
    rw [show 2*x-y+(y-x)=x by ring,show 2*x-y+2*(y-x)=y by ring] at e
    exact e
  rcases le_total (2*y) (5*x) with hb|hb
  · have e := mid_value h₁ (sub_nonneg.mpr hb) (sub_nonneg.mpr ha)
    rw [show 5*x-2*y+2*(y-2*x)=x by ring,show 2*(5*x-2*y)+5*(y-2*x)=y by ring] at e
    exact e
  have e := high_value h₂ (show 0 ≤ x/2 by linarith only [hx])
    (show 0 ≤ y-5*(x/2) by linarith only [hb])
  rw [show 2*(x/2)=x by ring,show 5*(x/2)+(y-5*(x/2))=y by ring] at e
  exact e

theorem increment (h : rise p q r s t u v) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ value p q r s t u v x y := by
  have e := rise_value h hx (sub_nonneg.mpr hxy)
  rwa [show x+(y-x)=y by ring] at e

#print axioms on_cone
#print axioms increment
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Polynomial
end
end
