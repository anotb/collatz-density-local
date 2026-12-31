module
public import D37DeltaIcePentaEnds
import Mathlib.Tactic.Linarith

/-! With one open end, three distinct middle vertices feed the same
minimum. All active predecessors of the first middle vertex have level
three and belong to its five immediate predecessors. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
variable {U V : Fin 32 → ℕ} {p q : ℕ → ℝ}

private def pivots (w : Fin 32) : Finset (Fin 32) := {w+3,w+10,w+9}

private theorem paths : ∀ w : Fin 32,
    (pivots w).card = 3 ∧ w+3 ∈ pivots w ∧ 2 < c w (w+3) ∧
    ∀ g ∈ pivots w, ∃ y, c w y = 1 ∧ c y g = 1 ∧ c g (w+11) = 1 := by
  decide +kernel

private theorem capacity : ∀ g : Fin 32, #{i | c i g = 1} ≤ 5 := by
  decide +kernel

private theorem level_sum (A : Finset (Fin 32)) (u : Fin 32 → ℕ)
    (f : ℕ → ℝ) (k : ℕ) (h : ∀ i ∈ A, u i = k) :
    (∑ i ∈ A, f (u i)) = (A.card:ℝ)*f k := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi => by rw [h i hi]

private theorem high_left (H : Panel U V p q) (hh : ¬∃ g, botGap (rev V) (rev U) g)
    (y : Fin 32) (hy : 3 ≤ V y) : 3 ≤ U y := by
  by_contra h
  have := H.max y
  have he := (H.ends y).2
  apply hh
  refine ⟨-y,?_⟩
  unfold botGap rev
  rw [neg_neg]
  omega

private theorem middle_pair (H : Panel U V p q) (hh : ¬∃ g, botGap (rev V) (rev U) g)
    {w z : Fin 32} (hw : U w = 4) (hz : V z = 0)
    (g : Fin 32) (hg : g ∈ pivots w) : U g = 1 ∧ V g = 2 := by
  obtain ⟨y,h₁,h₂,h₃⟩ := (paths w).2.2.2 g hg
  rw [← H.sole hh w z hw hz] at h₃
  have hy := H.edge w y
  have h₄ := high_left H hh y (by omega)
  have h₅ := H.edge y g
  have h₆ := H.edge g z
  have hv : 2 ≤ V g := by omega
  have hu : U g ≤ 1 := by omega
  have ne : U g ≠ 0 := by
    intro h
    have := (H.ends g).1 h
    omega
  have top : ¬ 3 ≤ V g := by
    intro h
    have := high_left H hh g h
    omega
  exact ⟨by omega,by omega⟩

private theorem first_bound (H : Panel U V p q) (hh : ¬∃ g, botGap (rev V) (rev U) g)
    {w z : Fin 32} (hw : U w = 4) (hz : V z = 0)
    (h : ∀ i ∈ pivots w, U i = 1 ∧ V i = 2) :
    3*p 1 ≤ q 0-p 0 := by
  have hu := H.ord z
  have huz : U z = 0 := by omega
  have hn : z ∉ pivots w := fun he => by have := (h z he).1; omega
  have he := H.hall (insert z (pivots w)) {z} (by
    intro i hi j hj
    have h₀ : V j = 0 := by
      rcases mem_insert.mp hi with ei | hi
      · subst i
        omega
      obtain ⟨hu',hv'⟩ := h i hi
      by_contra hne
      have eq := (pdiag i j).mp (by omega)
      subst j
      omega
    exact mem_singleton.mpr ((H.sole hh w j hw h₀).trans (H.sole hh w z hw hz).symm))
  have hp := level_sum (pivots w) U p 1 (fun i hi => (h i hi).1)
  rw [sum_insert hn,sum_singleton,huz,hz,hp,(paths w).1,Nat.cast_ofNat] at he
  linarith only [he]


private theorem last_bound (H : Panel U V p q)
    {w g : Fin 32} (hw : U w = 4) (uniqueHi : ∀ i, U i = 4 → i = w)
    (hg : U g = 1 ∧ V g = 2) (hc : 2 < c w g) :
    ∃ b : ℝ, 1 ≤ b ∧ b ≤ 5 ∧ q 2 + b*q 3 + q 4 ≤ b*p 3 + p 4 := by
  let A := univ.filter fun i => U i = V g + c i g
  have ha : 0 < A.card := by
    obtain ⟨i,hi⟩ := H.dst g
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have act (i) (hi : i ∈ A) : U i = 3 ∧ V i = 3 ∧ c i g = 1 := by
    have e : U i = V g + c i g := (mem_filter.mp hi).2
    have h₁ : c i g ≠ 0 := by
      intro h
      have eq := (pdiag i g).mp h
      subst i
      omega
    have h₂ : U i ≠ 4 := by
      intro h
      have eq := uniqueHi i h
      subst i
      omega
    have h₃ := H.ord i
    have h₄ := H.max i
    have h₅ := (H.ends i).2
    omega
  have hc' : A.card ≤ 5 := by
    refine (card_le_card ?_).trans (capacity g)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(act i hi).2.2⟩
  have hv : V w = 4 := by have := H.ord w; have := H.max w; omega
  have hw' : w ∉ A := by
    intro he
    have := (act w he).1
    omega
  have hg' : g ∉ insert w A := by
    intro he
    rcases mem_insert.mp he with e | e
    · subst g
      omega
    have := (act g e).1
    omega
  have he := H.back (insert w A) (insert g (insert w A)) (by
    intro j hj i hi
    rcases mem_insert.mp hj with e | hj
    · subst j
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hi⟩))
    by_cases h : U i = 4
    · exact mem_insert.mpr (.inl (uniqueHi i h))
    have h₁ : 3 ≤ V j := by
      rcases mem_insert.mp hj with e | e
      · subst j
        omega
      have := (act j e).2.1
      omega
    have h₂ := (H.ord i).trans (H.max i)
    have eq := (pdiag i j).mp (by omega)
    exact eq.symm ▸ hj)
  have hp := level_sum A U p 3 (fun i hi => (act i hi).1)
  have hq := level_sum A V q 3 (fun i hi => (act i hi).2.1)
  rw [sum_insert hg',sum_insert hw',sum_insert hw',hg.2,hv,hw,hp,hq] at he
  exact ⟨A.card,by exact_mod_cast (show 1 ≤ A.card from ha),by exact_mod_cast hc',by linarith only [he]⟩

theorem Panel.lone (H : Panel U V p q) (hh : ¬∃ g, botGap (rev V) (rev U) g) :
    ∃ b : ℝ, 1 ≤ b ∧ b ≤ 5 ∧ 3*p 1 ≤ q 0-p 0 ∧
      q 2 + b*q 3 + q 4 ≤ b*p 3 + p 4 := by
  obtain ⟨w,hw⟩ := H.high
  obtain ⟨z,hz⟩ := H.low
  have uniqueHi (i) (hi : U i = 4) : i = w :=
    add_right_cancel ((H.sole hh i z hi hz).symm.trans (H.sole hh w z hw hz))
  have h := middle_pair H hh hw hz
  obtain ⟨b,hb,hu,he⟩ := last_bound H hw uniqueHi (h _ (paths w).2.1) (paths w).2.2.1
  exact ⟨b,hb,hu,first_bound H hh hw hz h,he⟩

#print axioms Panel.lone
end CollatzLocal.Narrow.DensityRoute.Port.Clip.Penta
end
end
