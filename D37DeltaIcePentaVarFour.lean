module
public import D37DeltaIcePentaVarCharts
public import D37DeltaIcePentaHistType
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Verify the ordinary and first-derivative coefficients of the
variance polynomial for every admissible positive-endpoint histogram. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta.Polynomial
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000

abbrev Ticket {R : Type} [CommRing R] [LE R] (a b c d : R) : Prop :=
  Charts (393*a^2) (286*a*b) (393*b^2-1214*a*c) (286*b*c-3714*a*d)
    (393*c^2-1214*b*d) (286*c*d) (393*d^2) ∧
  Charts 0 (286*a*b) (786*b^2-1214*a*c) (572*b*c)
    (786*c^2-1214*b*d) (286*c*d) 0

private theorem cast {a b c d : ℤ} (h : Ticket a b c d) : Ticket (a:ℝ) b c d := by
  unfold Ticket Charts low high Pos at h ⊢
  exact_mod_cast h

private def Pass (a b c d : ℕ) : Prop :=
  0 < d → Shapes a b c d →
  Ticket (a:ℤ) b c d ∧ Ticket (d:ℤ) c b a

private instance (a b c d : ℕ) : Decidable (Pass a b c d) := by
  unfold Pass Shapes Ticket Charts low high Pos
  infer_instance

private theorem points : ∀ a : Fin 11, ∀ b : Fin 32, ∀ d : Fin 11,
    Pass a b (32-(a.val+b.val+d.val)) d := by
  decide +kernel

private theorem ends : ∀ a : Fin 33, ∀ d : Fin 33, 0 < a.val → 0 < d.val →
    d.val ≤ g32 a.val → a.val < 11 ∧ d.val < 11 := by
  decide +kernel

private theorem cert {a b c d : ℕ} (h : Shapes a b c d) (hd : 0 < d) :
    Ticket (a:ℝ) b c d ∧ Ticket (d:ℝ) c b a := by
  have hc := h
  obtain ⟨ha,hs,_,_,hg⟩ := hc
  have bound : a < 11 ∧ d < 11 := ends ⟨a,by omega⟩ ⟨d,by omega⟩ ha hd hg
  have eq : c = 32 - (a+b+d) := by omega
  have e : Pass a b c d := by
    rw [eq]
    exact points ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨d,by omega⟩
  obtain ⟨h₁,h₂⟩ := e hd h
  exact ⟨by simpa only [Int.cast_natCast] using cast h₁,
    by simpa only [Int.cast_natCast] using cast h₂⟩

def deficit (A B C D : ℝ) : ℝ :=
  393*(A+B+C+D)^2 -
    500*(A*B + 4*A*C + 9*A*D + B*C + 4*B*D + C*D)

private theorem cone {a b c d x y t : ℝ} (h : Ticket a b c d)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) (ht : 1 ≤ t) :
    0 ≤ deficit (a*x^3) (b*x^2*y*t) (c*x*y^2*t) (d*y^3) := by
  have h₀ := on_cone h.1 hx hxy
  have h₁ := on_cone h.2 hx hxy
  have hy := hx.trans hxy
  have h₂ : 0 ≤ 393*(b*x^2*y)^2 + 286*(b*x^2*y)*(c*x*y^2) +
      393*(c*x*y^2)^2 := by positivity
  exact (add_nonneg (add_nonneg h₀ (mul_nonneg h₁ (sub_nonneg.mpr ht)))
    (mul_nonneg h₂ (sq_nonneg (t-1)))).trans_eq (by unfold value deficit; ring)

theorem four {a b c d : ℕ} (h : Shapes a b c d) (hd : 0 < d)
    {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 1 ≤ t) :
    0 ≤ deficit (a*x^3) (b*x^2*y*t) (c*x*y^2*t) (d*y^3) := by
  rcases le_total x y with e | e
  · exact cone (cert h hd).1 (by positivity) (by positivity) hx e ht
  exact (cone (cert h hd).2 (by positivity) (by positivity) hy e ht).trans_eq
    (by unfold deficit; ring)

#print axioms four
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta.Polynomial
end
end
