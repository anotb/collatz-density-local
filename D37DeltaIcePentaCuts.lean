module
public import D37DeltaIcePentaType
public import D37DeltaIcePentaCutScalar
import Mathlib.Tactic.Linarith

/-! Neighbours of an extreme gap use disjoint binary directions. At heights
three, four and five at most four, three and two directions can occur. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem distances : ∀ i j : Fin 32, (c i j = 0 ↔ i = j) ∧ c i j ≤ 5 := by
  decide +kernel

theorem diagonal (i : Fin 32) : c i i = 0 := (distances i i).1.mpr rfl

theorem ceiling (i j : Fin 32) : c i j ≤ 5 := (distances i j).2

private def options (r : ℕ) : Finset ℕ :=
  if r = 2 then {1,2,4,8} else if r = 3 then {1,2,4} else {1,2}

private theorem table : ∀ x y : Fin 32, cost x = 1 → cost y = 1 →
    (3 ≤ cost ((x.val+y.val)%32) → x.val ∈ options 2 ∧ y.val ∈ options 2 ∧ x ≠ y) ∧
    (4 ≤ cost ((x.val+y.val)%32) → x.val ∈ options 3 ∧ y.val ∈ options 3 ∧ x ≠ y) ∧
    (5 ≤ cost ((x.val+y.val)%32) → x.val ∈ options 4 ∧ y.val ∈ options 4 ∧ x ≠ y) := by
  decide +kernel

private theorem directions (i g j : Fin 32) {r : ℕ} (hr : r=2 ∨ r=3 ∨ r=4)
    (ha : c i g = 1) (hb : c g j = 1) (hc : r+1 ≤ c i j) :
    delta i g ∈ options r ∧ delta g j ∈ options r ∧ delta i g ≠ delta g j := by
  have he : delta i j = (delta i g + delta g j)%32 := by unfold delta; omega
  unfold c at hc
  rw [he] at hc
  have t := table ⟨delta i g, Nat.mod_lt _ (by decide : 0 < 32)⟩
    ⟨delta g j, Nat.mod_lt _ (by decide : 0 < 32)⟩ ha hb
  rcases hr with rfl|rfl|rfl
  · obtain ⟨h,k,q⟩ := t.1 hc
    exact ⟨h,k,fun w => q (Fin.ext w)⟩
  · obtain ⟨h,k,q⟩ := t.2.1 hc
    exact ⟨h,k,fun w => q (Fin.ext w)⟩
  · obtain ⟨h,k,q⟩ := t.2.2 hc
    exact ⟨h,k,fun w => q (Fin.ext w)⟩

private theorem injective (g i j : Fin 32) :
    (delta i g = delta j g → i=j) ∧ (delta g i = delta g j → i=j) := by
  unfold delta
  constructor <;> intro h <;> apply Fin.ext <;> omega

private theorem sizes (A B : Finset (Fin 32)) (g : Fin 32)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (ha : ∀ i ∈ A, c i g = 1) (hb : ∀ j ∈ B, c g j = 1)
    {r : ℕ} (hr : r = 2 ∨ r = 3 ∨ r = 4)
    (h : ∀ i ∈ A, ∀ j ∈ B, r+1 ≤ c i j) :
    (r=2 ∧ (B.card:ℝ)*A.card ≤ 4) ∨ (r=3 ∧ (B.card:ℝ)*A.card ≤ 2) ∨
      (r=4 ∧ (B.card:ℝ)*A.card ≤ 1) := by
  obtain ⟨i,hi⟩ := hA
  obtain ⟨j,hj⟩ := hB
  let f := fun v : Fin 32 => delta v g
  let e := fun v : Fin 32 => delta g v
  have ha' : (A.image f).card = A.card :=
    card_image_of_injective _ (fun _ _ z => (injective g _ _).1 z)
  have hb' : (B.image e).card = B.card :=
    card_image_of_injective _ (fun _ _ z => (injective g _ _).2 z)
  have hd : Disjoint (A.image f) (B.image e) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,hv'⟩ := mem_image.mp hy
    exact (directions u g v hr (ha _ hu) (hb _ hv) (h _ hu _ hv)).2.2 hv'.symm
  have hu : A.image f ∪ B.image e ⊆ options r := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      exact (directions u g j hr (ha _ hu) (hb _ hj) (h _ hu _ hj)).1
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      exact (directions i g v hr (ha _ hi) (hb _ hv) (h _ hi _ hv)).2.1
  have hc := card_le_card hu
  rw [card_union_of_disjoint hd,ha',hb'] at hc
  have ha₀ := card_pos.mpr (show A.Nonempty from ⟨i,hi⟩)
  have hb₀ := card_pos.mpr (show B.Nonempty from ⟨j,hj⟩)
  rcases hr with rfl|rfl|rfl
  · rw [show (options 2).card = 4 by decide] at hc
    have short : B.card*A.card ≤ 4 := by
      rcases (show B.card=1 ∨ B.card=2 ∨ B.card=3 by omega) with h'|h'|h' <;> rw [h'] <;> omega
    exact Or.inl ⟨rfl,by exact_mod_cast short⟩
  · rw [show (options 3).card = 3 by decide] at hc
    have short : B.card*A.card ≤ 2 := by
      rcases (show B.card=1 ∨ B.card=2 by omega) with h'|h' <;> rw [h'] <;> omega
    exact Or.inr (Or.inl ⟨rfl,by exact_mod_cast short⟩)
  · rw [show (options 4).card = 2 by decide] at hc
    have short : B.card*A.card ≤ 1 := by rw [show B.card=1 by omega];omega
    exact Or.inr (Or.inr ⟨rfl,by exact_mod_cast short⟩)

variable {L : Line} {U V : Fin 32 → ℕ} {a d : ℝ}

theorem diag (G : Grid c a d L U V) (i : Fin 32) : U i ≤ V i := by
  simpa only [diagonal,add_zero] using G.edge i i

theorem middle (G : Grid c a d L U V) {g : Fin 32} (hg : U g < V g) {R : ℕ}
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

theorem no_extreme (ha : 0 < a) (hd : 5*a < d) (had : d*a ≤ 26/100)
    (G : Grid c a d L U V) {r : ℕ} (hr : r=2 ∨ r=3 ∨ r=4)
    (hm : ∀ i, U i ≤ r+1) {g : Fin 32} (hu : U g=1) (hv : V g=r) : False := by
  let A := univ.filter (fun i => U i = V g + c i g)
  let B := univ.filter (fun j => U g = V j + c g j)
  have hA : A.Nonempty := by obtain ⟨i,hi⟩ := G.dst g; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hB : B.Nonempty := by obtain ⟨i,hi⟩ := G.src g; exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have H (i : Fin 32) (hi : i ∈ A) :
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
  have B₀ (j : Fin 32) (hj : j ∈ B) :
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
  refine no_gap (L:=L) ha hd had (show 0 ≤ (B.card:ℝ) by positivity)
    (show 0 ≤ (A.card:ℝ) by positivity) hn ?_ ?_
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

#print axioms no_extreme
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
