module
public import FanRiverWideWalk

/-! Direct crossings need no extra odd time. Count inputs by their
accelerated parent and valuation, then choose one new unit per parent. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.River.Wide
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime
open Source.Contact.Secondary.Growth (first up first_props up_props)
open scoped Classical

set_option maxHeartbeats 1500000

private theorem rise_to {N p : ℕ} (fuel : ℕ) {x : ℕ} (h : x < 4*N)
    (ho : Odd x) (hp : collatzAccel x = p) (hf : N ≤ x+fuel) :
    ∃ y, N ≤ y ∧ y < 4*N ∧ Odd y ∧ collatzAccel y = p := by
  induction fuel generalizing x with
  | zero => exact ⟨x,by omega,h,ho,hp⟩
  | succ n ih =>
    by_cases hx : N ≤ x
    · exact ⟨x,hx,h,ho,hp⟩
    obtain ⟨o,e,_⟩ := up_props ho
    exact ih (x:=up x) (by unfold up;omega) o (e.trans hp) (by unfold up;omega)

private theorem unit_above {N p : ℕ} (h : p < N) (ho : Odd p) (hu : p%3 ≠ 0) :
    ∃ y, N ≤ y ∧ y < 16*N ∧ Odd y ∧ y%3 ≠ 0 ∧ collatzAccel y = p := by
  obtain ⟨o,e,_⟩ := first_props ho hu
  obtain ⟨x,hx,hb,ox,ex⟩ := rise_to (N:=N) N (x:=first p)
    (by unfold first;split <;> omega) o e (by omega)
  by_cases h3 : x%3=0
  · obtain ⟨o',e',_⟩ := up_props ox
    exact ⟨up x,by unfold up;omega,by unfold up;omega,o',by unfold up;omega,e'.trans ex⟩
  exact ⟨x,hx,by omega,ox,h3,ex⟩

private theorem parent_unit (x : ℕ) : collatzAccel x%3 ≠ 0 := by
  intro h
  have d : 3 ∣ 2^Source.Ray.valuation x * collatzAccel x :=
    dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h) _
  rw [show 2^Source.Ray.valuation x * collatzAccel x = 3*x+1 from
    two_pow_mul_collatzAccel _] at d
  omega

/-- The precise valuation, between 1 and 42, separates starts with
the same parent. -/
private theorem parent_count {A : Finset ℕ}
    (ha : ∀ y ∈ A, Odd y ∧ Source.Ray.valuation y ≤ 42) :
    A.card ≤ 42*(A.image collatzAccel).card := by
  let tag := fun y => (Source.Ray.valuation y-1,collatzAccel y)
  rw [← card_range 42,← card_product]
  apply card_le_card_of_injOn tag
  · intro y hy
    have hl := (Source.Ray.isOdd _).mpr (ha y hy).1
    have hu := (ha y hy).2
    exact mem_product.mpr ⟨mem_range.mpr (show Source.Ray.valuation y-1 < 42 by omega),
      mem_image_of_mem collatzAccel hy⟩
  intro x hx y hy e
  have d : Source.Ray.valuation x-1 = Source.Ray.valuation y-1 := congrArg Prod.fst e
  have a : collatzAccel x = collatzAccel y := congrArg Prod.snd e
  have hx' := (Source.Ray.isOdd _).mpr (ha x hx).1
  have hy' := (Source.Ray.isOdd _).mpr (ha y hy).1
  have v : Source.Ray.valuation x = Source.Ray.valuation y := by omega
  have b : 2^Source.Ray.valuation x * collatzAccel x = 3*x+1 :=
    two_pow_mul_collatzAccel _
  rw [a,v,show 2^Source.Ray.valuation y * collatzAccel y = 3*y+1 from
    two_pow_mul_collatzAccel _] at b
  omega

theorem shrink {A : Finset ℕ} {T R : ℕ}
    (ha : ∀ y ∈ A, 2^T ≤ y ∧ Odd y ∧ y%3≠0 ∧ Source.Ray.valuation y≤42 ∧
      collatzAccel y < 2^T ∧ ∃ i ≤ R, collatzAccel^[i] y = 1) :
    ∃ S : Finset ℕ, (∀ y ∈ S, 2^T ≤ y ∧ y < 2^(T+4) ∧ Odd y ∧ y%3 ≠ 0 ∧
      ∃ i ≤ R, collatzAccel^[i] y = 1) ∧ A.card ≤ 42*S.card := by
  let P := A.image collatzAccel
  have pick (p : ℕ) : ∃ y, p ∈ P → 2^T ≤ y ∧ y < 2^(T+4) ∧ Odd y ∧
      y%3 ≠ 0 ∧ (∃ i ≤ R, collatzAccel^[i] y = 1) ∧ collatzAccel y = p := by
    by_cases hp : p ∈ P
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      obtain ⟨lo,_,_,_,hi,i,hi',done⟩ := ha _ hx
      have o := odd_collatzAccel x
      obtain ⟨y,lb,ub,oy,uy,e⟩ := unit_above hi o (parent_unit x)
      refine ⟨y,fun _ => ⟨lb,by rw [pow_add,Nat.mul_comm];exact ub,oy,uy,⟨i,hi',?_⟩,e⟩⟩
      cases i with
      | zero =>
        rw [Function.iterate_zero_apply] at done
        have h := o.pos
        omega
      | succ i =>
        rw [Function.iterate_succ_apply,e]
        rwa [Function.iterate_succ_apply] at done
    exact ⟨0,fun h => (hp h).elim⟩
  let rep := fun p => Classical.choose (pick p)
  have eq (p : ℕ) (hp : p ∈ P) : collatzAccel (rep p) = p :=
    (Classical.choose_spec (pick p) hp).2.2.2.2.2
  have inj : Set.InjOn rep P := by
    intro p hp q hq h
    exact (eq p hp).symm.trans ((congrArg collatzAccel h).trans (eq q hq))
  refine ⟨P.image rep,?_,?_⟩
  · intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨lo,hi,o,u,r,_⟩ := Classical.choose_spec (pick p) hp
    exact ⟨lo,hi,o,u,r⟩
  · rw [card_image_of_injOn inj]
    exact parent_count (A:=A) fun y hy => ⟨(ha y hy).2.1,(ha y hy).2.2.2.1⟩

#print axioms shrink
end CollatzLocal.Narrow.DensityRoute.Port.River.Wide
end
