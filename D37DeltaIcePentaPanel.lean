module
public import D37DeltaIcePentaType
import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Finset Gauss
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
variable {U V : Fin 32 → ℕ} {p q : ℕ → ℝ}

structure Panel (U V : Fin 32 → ℕ) (p q : ℕ → ℝ) : Prop where
  low : ∃ i, V i = 0
  high : ∃ i, U i = 4
  ord : ∀ i, U i ≤ V i
  max : ∀ i, V i ≤ 4
  edge : ∀ i j, U i ≤ V j + c i j
  src : ∀ i, ∃ j, U i = V j + c i j
  dst : ∀ j, ∃ i, U i = V j + c i j
  no : ∀ i, U i = 1 → V i = 3 → False
  hall : ∀ A B : Finset (Fin 32), (∀ i ∈ A, ∀ j, U i = V j + c i j → j ∈ B) →
    (∑ i ∈ A, p (U i)) ≤ ∑ j ∈ B, q (V j)
  back : ∀ A B : Finset (Fin 32), (∀ j ∈ B, ∀ i, U i = V j + c i j → i ∈ A) →
    (∑ j ∈ B, q (V j)) ≤ ∑ i ∈ A, p (U i)

def rev (u : Fin 32 → ℕ) (i : Fin 32) := 4 - u (-i)
def rf (f : ℕ → ℝ) (n : ℕ) := f (4-n)
def mirror (a : Finset (Fin 32)) := a.image Neg.neg
theorem pdiag : ∀ i j : Fin 32, c i j = 0 ↔ i = j := by decide +kernel
theorem pflip : ∀ i j : Fin 32, c (-j) (-i) = c i j := by decide +kernel

theorem mirror_mem (s : Finset (Fin 32)) (x : Fin 32) : x ∈ mirror s ↔ -x ∈ s := by
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rwa [neg_neg]
  · intro h
    exact mem_image.mpr ⟨-x,h,neg_neg _⟩

theorem mirror_sum (f : ℕ → ℝ) (u : Fin 32 → ℕ)
    (hu : ∀ i, u i ≤ 4) (s : Finset (Fin 32)) :
    ∑ i ∈ s, rf f (rev u i) = ∑ i ∈ mirror s, f (u i) := by
  unfold mirror
  rw [sum_image (fun i _ j _ h => neg_injective h)]
  refine sum_congr rfl fun i _ => ?_
  unfold rev rf
  rw [Nat.sub_sub_self (hu _)]

theorem Panel.reverse (H : Panel U V p q) : Panel (rev V) (rev U) (rf q) (rf p) := by
  have hu (i) := (H.ord i).trans (H.max i)
  have rel (i j : Fin 32) :
      rev V i = rev U j + c i j ↔ U (-j) = V (-i) + c (-j) (-i) := by
    rw [pflip]
    unfold rev
    have := hu (-j)
    have := H.max (-i)
    omega
  constructor
  · obtain ⟨i,hi⟩ := H.high
    exact ⟨-i,by simp [rev,hi]⟩
  · obtain ⟨i,hi⟩ := H.low
    exact ⟨-i,by simp [rev,hi]⟩
  · exact fun i => Nat.sub_le_sub_left (H.ord (-i)) _
  · exact fun _ => Nat.sub_le _ _
  · intro i j
    have he := H.edge (-j) (-i)
    rw [pflip] at he
    unfold rev
    omega
  · intro i
    obtain ⟨j,hj⟩ := H.dst (-i)
    exact ⟨-j,(rel _ _).mpr (by rwa [neg_neg])⟩
  · intro j
    obtain ⟨i,hi⟩ := H.src (-j)
    exact ⟨-i,(rel _ _).mpr (by rwa [neg_neg])⟩
  · intro i h g
    unfold rev at h g
    exact H.no (-i) (by omega) (by omega)
  · intro A B e
    rw [mirror_sum _ _ H.max,mirror_sum _ _ hu]
    refine H.back _ _ fun j hj i he => ?_
    rw [mirror_mem] at hj ⊢
    exact e (-j) hj (-i) ((rel _ _).mpr (by rwa [neg_neg,neg_neg]))
  · intro A B e
    rw [mirror_sum _ _ hu,mirror_sum _ _ H.max]
    refine H.hall _ _ fun i hi j he => ?_
    rw [mirror_mem] at hi ⊢
    exact e (-i) hi (-j) ((rel _ _).mpr (by rwa [neg_neg,neg_neg]))

def base (V : Fin 32 → ℕ) := univ.filter fun i => V i = 0
def botGap (U V : Fin 32 → ℕ) (g : Fin 32) := U g = 1 ∧ 1 < V g

theorem Panel.ends (H : Panel U V p q) (i : Fin 32) :
    (U i = 0 → V i = 0) ∧ (V i = 4 → U i = 4) := by
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := H.src i
    have he := (pdiag i j).mp (by omega)
    subst j
    omega
  · intro hi
    obtain ⟨j,hj⟩ := H.dst i
    have := (H.ord j).trans (H.max j)
    have he := (pdiag j i).mp (by omega)
    subst j
    omega

theorem in_base {i : Fin 32} : i ∈ base V ↔ V i = 0 := by simp [base]

theorem Panel.one (H : Panel U V p q) (h : ∃ g, botGap U V g) :
    p 1 ≤ (base V).card * (q 0 - p 0) := by
  obtain ⟨g,hg,hv⟩ := h
  have hn : g ∉ base V := fun h => by have := in_base.mp h; omega
  have hd (i) (hi : i ∈ base V) : U i = 0 := Nat.eq_zero_of_le_zero ((H.ord i).trans_eq (in_base.mp hi))
  have he := H.hall (insert g (base V)) (base V) (by
    intro i hi j hj
    rcases mem_insert.mp hi with rfl|hi
    · apply in_base.mpr
      by_contra h
      have := (pdiag i j).mp (by omega)
      subst j
      omega
    · apply in_base.mpr
      have := hd _ hi
      omega)
  rw [sum_insert hn,hg,
    sum_congr (g:=fun _ => p 0) (rfl : base V = base V) (fun i hi => by rw [hd i hi]),
    sum_congr (f:=fun i => q (V i)) (g:=fun _ => q 0) (rfl : base V = base V) (fun i hi => by rw [in_base.mp hi]),
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at he
  linarith only [he]

theorem levelCase : ∀ i j : Fin 32, 4 ≤ c i j →
    (∃ g : Fin 32, c i g = 1 ∧ c g j = 1) ∨
      ((j = i+11 ∨ j = i+15 ∨ j = i+19) ∧
       (j = i+11 ∨ ∃ g : Fin 32, c i g = 1 ∧ c g j ≤ 2)) := by decide +kernel

theorem Panel.rel (H : Panel U V p q) {x y} (hx : x ∈ base (rev U)) (hy : y ∈ base V) :
    y = -x+11 ∨ y = -x+15 ∨ y = -x+19 := by
  have hb := in_base.mp hx
  unfold rev at hb
  have hu : U (-x) = 4 := by have := (H.ord (-x)).trans (H.max _); omega
  have hv := in_base.mp hy
  have := H.edge (-x) y
  rcases levelCase (-x) y (by omega) with ⟨g,l,r⟩|e
  · have h₁ := H.edge (-x) g
    have h₂ := H.edge g y
    have h0 := (H.ends g).1
    have h1 := (H.ends g).2
    have h3 := H.max g
    exact (H.no g (by omega) (by omega)).elim
  · exact e.1

#print axioms Panel.one
#print axioms Panel.reverse
#print axioms Panel.rel
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
