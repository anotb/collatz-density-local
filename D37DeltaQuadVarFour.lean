module
public import D37DeltaQuadVarCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! All four-level histograms are handled by 15 short tests. The middle
two masses have a common multiplier t. For fixed x ≤ y, expand the
variance deficit as a quadratic in t−1. Check the constant term on three
cones and the linear term on one. The remaining coefficient is positive. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Polynomial
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

def Four (a b c d : ℕ) : Prop :=
  a+b+c+d = 16 ∧ 0 < a ∧ 0 < d ∧ a ≤ 2 ∧ d ≤ 2 ∧
  a+d ≤ 3 ∧ 2*a+2 ≤ b ∧ 2*d+2 ≤ c

theorem Four.reflect {a b c d : ℕ} (h : Four a b c d) : Four d c b a := by
  unfold Four at *
  omega

abbrev Ticket {R : Type} [CommRing R] [LE R] (a b c d : R) : Prop :=
  Charts (2723*a^2) (1446*a*b) (2723*b^2-10554*a*c) (1446*b*c-30554*a*d)
    (2723*c^2-10554*b*d) (1446*c*d) (2723*d^2) ∧
  rise 0 (1446*a*b) (5446*b^2-10554*a*c) (2892*b*c)
    (5446*c^2-10554*b*d) (1446*c*d) 0

private theorem cast {a b c d : ℤ} (h : Ticket a b c d) : Ticket (a:ℝ) b c d := by
  unfold Ticket Charts low mid high rise Pos at h ⊢
  exact_mod_cast h

private def Pass (a b c d : ℕ) : Prop := Four a b c d → Ticket (a:ℤ) b c d

private instance (a b c d : ℕ) : Decidable (Pass a b c d) := by
  unfold Pass Four Ticket Charts low mid high rise Pos
  infer_instance

private theorem points : ∀ a : Fin 3, ∀ b : Fin 11, ∀ d : Fin 3,
    Pass a b (16-(a.val+b.val+d.val)) d := by
  decide +kernel

private theorem cert {a b c d : ℕ} (h : Four a b c d) : Ticket (a:ℝ) b c d := by
  have hh := h
  unfold Four at hh
  have eq : c = 16 - (a+b+d) := by omega
  have e : Pass a b c d := by
    rw [eq]
    exact points ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨d,by omega⟩
  simpa only [Int.cast_natCast] using cast (e h)

def deficit (A B C D : ℝ) : ℝ :=
  2723*(A+B+C+D)^2 -
    4000*(A*B + 4*A*C + 9*A*D + B*C + 4*B*D + C*D)

private theorem cone {a b c d x y t : ℝ} (h : Ticket a b c d)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) (ht : 1 ≤ t) :
    0 ≤ deficit (a*x^3) (b*x^2*y*t) (c*x*y^2*t) (d*y^3) := by
  have h₀ := on_cone h.1 hx hxy
  have h₁ := increment h.2 hx hxy
  have hy := hx.trans hxy
  have h₂ : 0 ≤ 2723*(b*x^2*y)^2 + 1446*(b*x^2*y)*(c*x*y^2) +
      2723*(c*x*y^2)^2 := by positivity
  exact (add_nonneg (add_nonneg h₀ (mul_nonneg h₁ (sub_nonneg.mpr ht)))
    (mul_nonneg h₂ (sq_nonneg (t-1)))).trans_eq (by unfold value deficit; ring)

theorem four {a b c d : ℕ} (h : Four a b c d)
    {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 1 ≤ t) :
    0 ≤ deficit (a*x^3) (b*x^2*y*t) (c*x*y^2*t) (d*y^3) := by
  rcases le_total x y with e | e
  · exact cone (cert h) (by positivity) (by positivity) hx e ht
  exact (cone (cert h.reflect) (by positivity) (by positivity) hy e ht).trans_eq
    (by unfold deficit; ring)

#print axioms four
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad.Polynomial
end
end




