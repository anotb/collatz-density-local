module
public import D37DeltaIcePentaPanel
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Finset Gauss
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
variable {U V : Fin 32 → ℕ} {p q : ℕ → ℝ}

theorem Panel.sole (H : Panel U V p q) (hh : ¬∃ g, botGap (rev V) (rev U) g)
    (w z : Fin 32) (hw : U w = 4) (hz : V z = 0) : z = w+11 := by
  have he := H.edge w z
  have s (g : Fin 32) (a : c w g = 1) (b : c g z ≤ 2) : False := by
    have hc := H.edge w g
    have he' := H.edge g z
    have hv := H.max g
    have hu := (H.ends g).2
    apply hh
    refine ⟨-g,?_⟩
    unfold botGap rev
    rw [neg_neg]
    omega
  rcases levelCase w z (by omega) with ⟨g,a,b⟩|⟨_,h|⟨g,a,b⟩⟩
  · exact (s g a (by omega)).elim
  · exact h
  · exact (s g a b).elim

#print axioms Panel.sole
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
