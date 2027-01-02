module
public import FanGaleTurnData

/-! Each row is invertible in the incoming residue once the terminal
residue is known. The two extra trits divide the class cost by nine. -/
@[expose] public section
noncomputable section
namespace CollatzLocal.TritCube.Path.Fan.GaleTurn
open Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

variable {m l t k F dA : ℕ} {B : Finset ℕ}

def turns (l : ℕ) (E : Finset ℕ) :=
  (range (3^(l+2))).filter (fun x => ∃ j ∈ range 1458, ∃ y ∈ E,
    start j x ≡ offset j + 9*y [MOD 3^(l+2)])

theorem turns_card (l : ℕ) (E : Finset ℕ) :
    (turns l E).card ≤ 1458*E.card := by
  have h : ∀ x ∈ turns l E, ∃ pair ∈ range 1458 ×ˢ E,
      start pair.1 x ≡ offset pair.1 + 9*pair.2 [MOD 3^(l+2)] := by
    intro x hx
    obtain ⟨j,hj,y,hy,he⟩ := (mem_filter.mp hx).2
    exact ⟨(j,y),mem_product.mpr ⟨hj,hy⟩,he⟩
  choose! f hf he using h
  have hin : Set.InjOn f (turns l E : Set ℕ) := by
    intro x hx y hy hh
    have a := he x hx
    rw [hh] at a
    have hc := Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left (l+2)).pow_right (span (f y).1))
      (show 2^span (f y).1*x ≡ 2^span (f y).1*y [MOD 3^(l+2)] from a.trans (he y hy).symm)
    change x%3^(l+2) = y%3^(l+2) at hc
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] at hc
  have hc := card_le_card_of_injOn f hf hin
  rwa [card_product,card_range] at hc

theorem turns_density (l : ℕ) (E : Finset ℕ) :
    density (l+2) (turns l E) ≤ 162*density l E := by
  have hh : ((turns l E).card:ℝ) ≤ 1458*E.card := by exact_mod_cast turns_card l E
  rw [density,density,pow_add]
  field_simp
  linarith only [hh]

theorem cover (win : ∀ A : Finset ℕ, A.Nonempty → (∀ x ∈ A, x%243 = 146) →
      (∀ x ∈ A, ∀ y ∈ A, code l t x = code l t y → x=y) →
      1/2^dA < 162*density l A → ∃ x ∈ A, 1/2^F < gain x t m k B) :
    density (l+2) (turns l (TideTurn.bad l t m k F B)) ≤ 1/2^dA := by
  refine (turns_density _ _).trans ?_
  by_contra! he
  obtain ⟨A,hc,hs,hi⟩ := TideTurn.lift_bad l t m k F B
  have hh : 1/2^dA < 162*density l A := by rw [density,hc]; exact he
  have hn : A.Nonempty := by
    by_contra h₀
    rw [not_nonempty_iff_eq_empty.mp h₀] at hh
    simp [density] at hh
    exact (not_lt_of_ge (by positivity)) hh
  obtain ⟨x,hx,hg⟩ := win A hn (fun _ hy => (hs _ hy).1) hi hh
  exact (not_lt_of_ge (hs _ hx).2) hg


theorem valid {x : ℕ} (hu : x%3≠0)
    (he : x%3^(l+2) ∉ turns l (TideTurn.bad l t m k F B)) :
    ∃ j, 13 ≤ span j ∧ span j ≤ 36 ∧
      ∃ y, start j x = offset j + 9*y ∧ y%3≠0 ∧ 1/2^F < gain y t m k B := by
  obtain ⟨j,hj,h₀,h₁,y,hy,hr⟩ := row hu
  refine ⟨j,h₀,h₁,y,hr,by omega,?_⟩
  by_contra! hn
  apply he
  have hm : y%3^l ∈ TideTurn.bad l t m k F B :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),y,hy,rfl,hn⟩
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),j,
    mem_range.mpr hj,_,hm,?_⟩
  change start j (x%3^(l+2)) % 3^(l+2) = (offset j + 9*(y%3^l)) % 3^(l+2)
  have ht : start j (x%3^(l+2)) % 3^(l+2) = start j x % 3^(l+2) := by
    rw [start,start,Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod]
  rw [ht,hr,show (3:ℕ)^(l+2)=9*3^l by rw [pow_add,mul_comm];rfl]
  rw [← Nat.add_mod_mod,Nat.mul_mod_mul_left]

#print axioms cover
#print axioms valid
end CollatzLocal.TritCube.Path.Fan.GaleTurn
end
end
