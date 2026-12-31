module
public import D37DeltaQuadScalar
public import D37DeltaQuadCuts
public import D37DeltaQuadHist
public import D37DeltaQuadVar
public import D37DeltaQuadMove
import Mathlib.Tactic.Linarith

/-! The physical four-bit digit has a Gaussian comparison with the
smaller variance coefficient 68075/100000. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
open Finset Gauss

set_option maxHeartbeats 3500000
set_option maxRecDepth 9500

private theorem tidy {a d : ℝ} {L : Line} {U V : Fin 16 → ℕ}
    (ha : 0 < a) (hd : 4*a < d) (had : d*a ≤ 39/100)
    (G : Grid c a d L U V) : U = V := by
  by_contra h
  obtain ⟨r,l,m,hl,hm,hc,h₀,h₁⟩ := cuts G h
  exact no_gap ha hd had hl hm hc h₀ h₁

theorem four : Compare (68075/100000) := by
  intro a d s ha hd had hs hv p q hp hq h
  let P := fun i : Fin 16 => p i
  let Q := fun j : Fin 16 => min 1 (q j)
  have hf : Feasible (price c a d) P Q := by
    refine ⟨fun i => hp _ i.isLt,fun j =>
      ⟨le_min zero_le_one (hq j j.isLt),min_le_left _ _⟩,?_⟩
    intro i j
    exact le_min (shift_mem _ (hp i i.isLt)).2 (h _ i.isLt _ j.isLt)
  have hP : avg P = (∑ i ∈ range 16, p i)/16 := by
    simp only [avg,P,Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_eq_sum_range]
  have hQ : avg Q ≤ (∑ j ∈ range 16, q j)/16 := by
    unfold avg
    rw [Fintype.card_fin, Nat.cast_ofNat, ← Fin.sum_univ_eq_sum_range]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun _ _ => min_le_right _ _)) (by norm_num)
  rw [← hP]
  apply le_trans _ hQ
  by_contra! hfail
  obtain ⟨u,w,ho⟩ := optimal_of_failure hf (show 0 < defect (s*d) P Q from sub_pos.mpr hfail)
  have sep (i j : Fin 16) : u i < w j := by
    have he := ho.edge i j
    have hc : (c i j : ℝ) ≤ 4 := by exact_mod_cast ceiling i j
    unfold price at he
    linarith only [he,hd,mul_le_mul_of_nonneg_right hc ha.le]
  obtain ⟨L,U,V,G,hu,hw⟩ := ho.grid ha diagonal sep
  have he := tidy ha hd had G
  subst V
  have hg := histogram G.root G.edge
  have hV := variance_tight hg ha hs hv L.x
  have hh := hV.comparison univ_nonempty hs (show (0:ℝ) ≤ d by linarith only [ha,hd])
  have hb := ho.bad
  have e₁ : u = fun i => L.x + U i * a := funext hu
  have e₂ : w = fun i => L.x + U i * a + d := funext hw
  have hc (z : ℝ) : d + z = z + d := add_comm d z
  simp only [mix,sub_zero,zero_add,card_univ,hc] at hh
  simp only [quality,defect,e₁,e₂,avg,Function.comp_def] at hb
  exact not_lt_of_ge hh (sub_pos.mp hb)

#print axioms four
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
end
end
