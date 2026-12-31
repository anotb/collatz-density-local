module
public import D37DeltaIcePentaPair
public import D37DeltaIcePentaCuts
public import D37DeltaIcePentaSide
public import D37DeltaIcePentaLone
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Finset Gauss
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
variable {U V : Fin 32 → ℕ} {p q : ℕ → ℝ}

theorem rev_rev (W : Fin 32 → ℕ) (h : ∀ i, W i ≤ 4) : rev (rev W) = W := by
  funext i
  unfold rev
  rw [neg_neg,Nat.sub_sub_self (h i)]

theorem Panel.impossible {a d : ℝ} {L : Line} (H : Panel U V (L.p a) (L.q a d))
    (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 22/100) : False := by
  by_cases hl : ∃ g, botGap U V g
  · by_cases hr : ∃ g, botGap (rev V) (rev U) g
    · exact H.both ha hd had hl hr
    obtain ⟨b,h₀,h₁,lo,hi⟩ := H.lone hr
    exact side (L:=L) ha hd had h₀ h₁ lo hi
  have hr : ¬∃ g, botGap (rev (rev U)) (rev (rev V)) g := by
    rw [rev_rev U (fun i => (H.ord i).trans (H.max i)),rev_rev V H.max]
    exact hl
  obtain ⟨b,h₀,h₁,lo,hi⟩ := H.reverse.lone hr
  exact side_flip (L:=L) ha hd had h₀ h₁ lo hi

private theorem wideGap : ∀ i j : Fin 32, c i j = 5 →
    ∃ g, c i g = 1 ∧ c g j = 1 := by decide +kernel

theorem tidy {a d : ℝ} {L : Line} (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 22/100)
    (G : Grid c a d L U V) : U = V := by
  have h26 : d*a ≤ 26/100 := by linarith only [had]
  obtain ⟨z,hz⟩ : ∃ z, V z = 0 := by
    obtain ⟨i,hi⟩ := G.root
    obtain ⟨j,hj⟩ := G.src i
    exact ⟨j,by omega⟩
  have hm (i) : U i ≤ 5 := by have := G.edge i z; have := ceiling i z; omega
  have hu (i) : U i ≤ 4 := by
    by_contra h
    have := G.edge i z
    have hle := ceiling i z
    obtain ⟨g,h₁,h₂⟩ := wideGap i z (by omega)
    have e := G.edge i g
    have f := G.edge g z
    have h₀ := middle G (g:=g) (by omega) hm
    exact no_extreme ha hd h26 G (r:=4) (by decide) hm (g:=g) (by omega) (by omega)
  by_cases wh : ∃ w, U w = 4
  · have hv (i) : V i ≤ 4 := by
      obtain ⟨j,hj⟩ := G.dst i
      have := hu j
      omega
    have panel : Panel U V (L.p a) (L.q a d) :=
      ⟨⟨z,hz⟩,wh,diag G,hv,G.edge,G.src,G.dst,
        fun _ h₁ h₂ => no_extreme ha hd h26 G (r:=3) (by decide) hu h₁ h₂,G.hall,G.back⟩
    exact (panel.impossible ha hd had).elim
  push Not at wh
  have h₃ (i) : U i ≤ 3 := by have := hu i;have := wh i;omega
  funext i
  rcases (diag G i).eq_or_lt with h|h
  · exact h
  have := middle G h h₃
  exact (no_extreme ha hd h26 G (r:=2) (by decide) h₃ (g:=i) (by omega) (by omega)).elim
#print axioms tidy
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
