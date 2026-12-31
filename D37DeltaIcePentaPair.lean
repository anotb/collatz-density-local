module
public import D37DeltaIcePentaPanel
public import D37DeltaIcePentaCut22
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Finset Gauss
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
variable {U V : Fin 32 → ℕ} {p q : ℕ → ℝ}

private def far (x y : Fin 32) := y = -x+11 ∨ y = -x+15 ∨ y = -x+19
private instance (x y : Fin 32) : Decidable (far x y) := by unfold far; infer_instance
private theorem far_sym : ∀ x y, far x y → far y x := by decide +kernel
private theorem far_only : ∀ x y : Fin 32, far y (-x+11) → far y (-x+19) → y=x := by decide +kernel

private theorem size3 (A B : Finset (Fin 32)) (hb : B.Nonempty)
    (he : ∀ x ∈ A, ∀ y ∈ B, far x y) :
    A.card ≤ 3 ∧ (A.card = 3 → B.card ≤ 1) := by
  obtain ⟨y,hy⟩ := hb
  let C : Finset (Fin 32) := {-y+11,-y+15,-y+19}
  have h : A ⊆ C := by
    intro x hx
    simp only [C,mem_insert,mem_singleton]
    exact far_sym x y (he x hx y hy)
  have hn : C.card ≤ 3 := card_le_three
  refine ⟨(card_le_card h).trans hn,?_⟩
  intro ha
  have heq := eq_of_subset_of_card_le h (by omega)
  refine card_le_one.mpr fun i hi j hj => ?_
  have k (z : Fin 32) (hz : z ∈ B) : z=y :=
    far_only y z (far_sym _ _ (he _ (by rw [heq];simp [C]) _ hz))
      (far_sym _ _ (he _ (by rw [heq];simp [C]) _ hz))
  exact (k _ hi).trans (k _ hj).symm

theorem Panel.both {a d : ℝ} {L : Line} (H : Panel U V (L.p a) (L.q a d))
    (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 22/100)
    (h : ∃ g, botGap U V g) (j : ∃ g, botGap (rev V) (rev U) g) : False := by
  obtain ⟨x,hx⟩ := H.low
  obtain ⟨y,hy⟩ := H.reverse.low
  have s := size3 (base V) (base (rev U)) ⟨y,in_base.mpr hy⟩
    (fun i hi l hl => far_sym _ _ (H.rel hl hi))
  have t := size3 (base (rev U)) (base V) ⟨x,in_base.mpr hx⟩
    (fun _ hi _ hl => H.rel hi hl)
  have hc : (base V).card*(base (rev U)).card ≤ 4 := by
    by_cases he : (base V).card=3
    · rw [he]; have := s.2 he; omega
    by_cases he' : (base (rev U)).card=3
    · rw [he']; have := t.2 he'; omega
    exact Nat.mul_le_mul (show (base V).card ≤ 2 by omega)
      (show (base (rev U)).card ≤ 2 by omega)
  exact no_gap22 (L:=L) ha hd had (by positivity) (by positivity)
    (by exact_mod_cast hc : ((base V).card:ℝ)*(base (rev U)).card ≤ 4)
    (H.one h) (H.reverse.one j)

#print axioms Panel.both
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
