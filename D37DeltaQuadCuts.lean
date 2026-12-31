module
public import D37DeltaQuadType
public import D37DeltaQuadOpt
import Mathlib.Tactic.Linarith

/-! Each off-diagonal level has predecessors at the top and successors
at the bottom. The four binary directions give a joint bound on their
numbers. Only three of the directions can be involved. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem distances : ∀ i j : Fin 16, (c i j = 0 ↔ i = j) ∧ c i j ≤ 4 ∧
    (c i j = 4 → ∃ g, c i g = 1 ∧ c g j = 1) := by decide +kernel

theorem diagonal (i : Fin 16) : c i i = 0 := (distances i i).1.mpr rfl

theorem ceiling (i j : Fin 16) : c i j ≤ 4 := (distances i j).2.1

private theorem directions : ∀ i g j : Fin 16, c i g = 1 → c g j = 1 → 3 ≤ c i j →
    delta i g ∈ ({1,2,4}:Finset ℕ) ∧ delta g j ∈ ({1,2,4}:Finset ℕ) ∧
      delta i g ≠ delta g j := by decide +kernel

private theorem unique_ends : ∀ i g j : Fin 16, c i j = 4 →
    (c i g = 4 → g = j) ∧ (c g j = 4 → g = i) := by decide +kernel

private theorem injective : ∀ g i j : Fin 16,
    (delta i g = delta j g → i=j) ∧ (delta g i = delta g j → i=j) := by decide +kernel

private theorem sizes (A B : Finset (Fin 16)) (g : Fin 16)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (ha : ∀ i ∈ A, c i g = 1) (hb : ∀ j ∈ B, c g j = 1)
    {r : ℕ} (hr : r = 2 ∨ r = 3)
    (h : ∀ i ∈ A, ∀ j ∈ B, r+1 ≤ c i j) :
    (r=2 ∧ (B.card:ℝ)*A.card ≤ 2) ∨ (r=3 ∧ (B.card:ℝ)*A.card ≤ 1) := by
  obtain ⟨i,hi⟩ := hA
  obtain ⟨j,hj⟩ := hB
  rcases hr with rfl|rfl
  · let f := fun v : Fin 16 => delta v g
    let e := fun v : Fin 16 => delta g v
    have ha' : (A.image f).card = A.card :=
      card_image_of_injective _ (fun _ _ z => (injective g _ _).1 z)
    have hb' : (B.image e).card = B.card :=
      card_image_of_injective _ (fun _ _ z => (injective g _ _).2 z)
    have hd : Disjoint (A.image f) (B.image e) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨v,hv,hv'⟩ := mem_image.mp hy
      exact (directions u g v (ha _ hu) (hb _ hv) (h _ hu _ hv)).2.2 hv'.symm
    have hu : A.image f ∪ B.image e ⊆ ({1,2,4} : Finset ℕ) := by
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        exact (directions u g j (ha _ hu) (hb _ hj) (h _ hu _ hj)).1
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        exact (directions i g v (ha _ hi) (hb _ hv) (h _ hi _ hv)).2.1
    have hc := card_le_card hu
    rw [card_union_of_disjoint hd,ha',hb',show ({1,2,4} : Finset ℕ).card=3 by decide] at hc
    have ha₀ := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
    have hb₀ := card_pos.mpr (show B.Nonempty from ⟨j,hj⟩)
    have short : B.card*A.card ≤ 2 := by
      rcases (show B.card=1 ∨ A.card=1 by omega) with h'|h' <;> rw [h'] <;> omega
    exact Or.inl ⟨rfl,by exact_mod_cast short⟩
  · have he (u) (hu : u ∈ A) (v) (hv : v ∈ B) : c u v = 4 :=
      Nat.le_antisymm (ceiling _ _) (h _ hu _ hv)
    have ea : A = {i} := eq_singleton_iff_unique_mem.mpr ⟨hi,fun x hx =>
      (unique_ends i x j (he _ hi _ hj)).2 (he _ hx _ hj)⟩
    have eb : B = {j} := eq_singleton_iff_unique_mem.mpr ⟨hj,fun x hx =>
      (unique_ends i x j (he _ hi _ hj)).1 (he _ hi _ hx)⟩
    exact Or.inr ⟨rfl,by simp [ea,eb]⟩

variable {L : Line} {U V : Fin 16 → ℕ} {a d : ℝ}

private theorem diag (G : Grid c a d L U V) (i : Fin 16) : U i ≤ V i := by
  simpa only [diagonal,add_zero] using G.edge i i

private theorem middle (G : Grid c a d L U V) {g : Fin 16} (hg : U g < V g) {R : ℕ}
    (hm : ∀ i, U i ≤ R) : 1 ≤ U g ∧ V g < R := by
  obtain ⟨i,hi⟩ := G.dst g
  obtain ⟨j,hj⟩ := G.src g
  have hu : c g j ≠ 0 := fun h => by
    have := (distances g j).1.mp h
    subst j
    omega
  have hv : c i g ≠ 0 := fun h => by
    have := (distances i g).1.mp h
    subst i
    omega
  have := hm i
  omega

private theorem witness (G : Grid c a d L U V) (h : U ≠ V) :
    ∃ r g, (r=2 ∨ r=3) ∧ (∀ i, U i ≤ r+1) ∧ U g = 1 ∧ V g = r := by
  obtain ⟨z,hz⟩ : ∃ z, V z = 0 := by
    obtain ⟨i,hi⟩ := G.root
    obtain ⟨z,he⟩ := G.src i
    exact ⟨z,by omega⟩
  have hm (i) : U i ≤ 4 := by have := G.edge i z; have := ceiling i z; omega
  by_cases ha : ∃ i, U i = 4
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨g,hg,hg'⟩ := (distances i z).2.2 (by
      have := G.edge i z; have := ceiling i z; omega)
    have h₁ := G.edge i g
    have h₂ := G.edge g z
    have hb := middle G (show U g < V g by omega) hm
    exact ⟨3,g,.inr rfl,hm,by omega,by omega⟩
  push Not at ha
  obtain ⟨g,hg⟩ := Function.ne_iff.mp h
  have hup (i) : U i ≤ 3 := by have := ha i;have := hm i;omega
  have hgt := lt_of_le_of_ne (diag G g) hg
  have hb := middle G hgt hup
  exact ⟨2,g,.inl rfl,hup,by omega,by omega⟩

theorem cuts (G : Grid c a d L U V) (h : U ≠ V) :
    ∃ (r : ℕ) (l m : ℝ), 0 ≤ l ∧ 0 ≤ m ∧ ((r=2 ∧ l*m ≤ 2) ∨ (r=3 ∧ l*m ≤ 1)) ∧
      L.p a 1 ≤ l * (L.q a d 0 - L.p a 0) ∧
      L.q a d r ≤ m * (L.p a (r+1) - L.q a d (r+1)) := by
  obtain ⟨r,g,hr,hm,hu,hv⟩ := witness G h
  let A := univ.filter (fun i => U i = V g + c i g)
  let B := univ.filter (fun j => U g = V j + c g j)
  have hA : A.Nonempty := by obtain ⟨i,hi⟩ := G.dst g; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hB : B.Nonempty := by obtain ⟨i,hi⟩ := G.src g; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have H (i : Fin 16) (hi : i ∈ A) :
      c i g = 1 ∧ U i = r+1 ∧ V i = r+1 := by
    have he := (mem_filter.mp hi).2
    have hp : c i g ≠ 0 := fun h₀ => by
      have := (distances i g).1.mp h₀
      subst i
      omega
    obtain ⟨j,hj⟩ := G.dst i
    have := hm i
    have := hm j
    have := diag G i
    omega
  have B₀ (j : Fin 16) (hj : j ∈ B) :
      c g j = 1 ∧ U j = 0 ∧ V j = 0 := by
    have he := (mem_filter.mp hj).2
    have hp : c g j ≠ 0 := fun h₀ => by
      have := (distances g j).1.mp h₀
      subst j
      omega
    have := diag G j
    omega
  have hn := sizes A B g hA hB (fun i hi => (H _ hi).1) (fun j hj => (B₀ _ hj).1)
    hr (fun i hi j hj => by
      have := G.edge i j
      have := H i hi
      have := B₀ j hj
      omega)
  refine ⟨r,B.card,A.card,by positivity,by positivity,hn,?_,?_⟩
  · have gg : g ∉ B := fun hg => by have := B₀ g hg; omega
    have x := G.hall (insert g B) B (by
      intro i hi j hj
      rcases mem_insert.mp hi with rfl|hi
      · exact mem_filter.mpr ⟨mem_univ _,hj⟩
      have he := B₀ i hi
      have eq := (distances i j).1.mp (by omega)
      rwa [← eq])
    rw [sum_insert gg,hu,
      sum_congr (f:=fun i => L.p a (U i)) (g:=fun _ => L.p a 0) (rfl : B=B)
        (fun i hi => by rw [(B₀ i hi).2.1]),
      sum_congr (f:=fun i => L.q a d (V i)) (g:=fun _ => L.q a d 0) (rfl : B=B)
        (fun i hi => by rw [(B₀ i hi).2.2]),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at x
    linarith only [x]
  · have gg : g ∉ A := fun hg => by have := H g hg;omega
    have x := G.back A (insert g A) (by
      intro j hj i hi
      rcases mem_insert.mp hj with rfl|hj
      · exact mem_filter.mpr ⟨mem_univ _,hi⟩
      have he := H j hj
      have := hm i
      have eq := (distances i j).1.mp (by omega)
      rwa [eq])
    rw [sum_insert gg,hv,
      sum_congr (f:=fun i => L.q a d (V i)) (g:=fun _ => L.q a d (r+1)) (rfl : A=A)
        (fun i hi => by rw [(H i hi).2.2]),
      sum_congr (f:=fun i => L.p a (U i)) (g:=fun _ => L.p a (r+1)) (rfl : A=A)
        (fun i hi => by rw [(H i hi).2.1]),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at x
    linarith only [x]

#print axioms cuts
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Quad
end
end
