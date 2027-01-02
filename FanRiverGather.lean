module
public import FanAge
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Delete the prescribed bad classes of roots and keep a single first
odd age. Each selected point carries its own reciprocal weight. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.PowerLift
open Finset Port

set_option maxHeartbeats 2200000

variable {l B h R : ℕ} {bad A : Finset ℕ}

private theorem river_lost_bound (hh : h+21 ≤ B) (hm : 3^l ≤ 2^B)
    (hd : Stage.fraction l bad ≤ 1/2^(h+4))
    (hu : ∀ x ∈ A, x < 2^(B+2)) (ha : ∀ x ∈ A, x%3^l ∈ bad) :
    A.card ≤ 2^(B-(h+1)) := by
  let q := 2^(B+2)/3^l+1
  have hc : A.card ≤ bad.card * q := by
    let tag := fun x : ℕ => (x%3^l,x/3^l)
    rw [← card_range q, ← card_product]
    apply card_le_card_of_injOn tag
    · intro x hx
      exact mem_product.mpr ⟨ha x hx,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (hu x hx).le))⟩
    intro x _ y _ he
    have a : x%3^l = y%3^l := congrArg Prod.fst he
    have b : x/3^l = y/3^l := congrArg Prod.snd he
    calc
      x = x%3^l + 3^l * (x/3^l) := (Nat.mod_add_div x _).symm
      _ = y := by rw [a,b,Nat.mod_add_div]
  have hb : bad.card * 2^(h+4) ≤ 3^l := by
    rw [Stage.fraction, div_le_div_iff₀ (by positivity) (by positivity),one_mul] at hd
    have hg : 3 * bad.card * 2^(h+4) ≤ 2*3^l := by exact_mod_cast hd
    rw [Nat.mul_assoc] at hg
    omega
  have hq : 3^l * q ≤ 8*2^B := by
    have hk := Nat.mul_div_le (2^(B+2)) (3^l)
    unfold q
    rw [Nat.mul_add,Nat.mul_one]
    have hpow : (2:ℕ)^(B+2) = 2^B*4 := by rw [pow_add]; rfl
    omega
  have ht : 2^(h+4) * A.card ≤ 2^(h+4) * 2^(B-(h+1)) := by
    calc
      _ ≤ 2^(h+4) * (bad.card * q) := Nat.mul_le_mul_left _ hc
      _ = (bad.card * 2^(h+4)) * q := by rw [← Nat.mul_assoc,Nat.mul_comm _ bad.card]
      _ ≤ 3^l * q := Nat.mul_le_mul_right _ hb
      _ ≤ 8*2^B := hq
      _ = _ := by
        rw [show (8:ℕ) = 2^3 by decide, ← pow_add, ← pow_add,
          show 3+B = h+4+(B-(h+1)) by omega]
  exact Nat.le_of_mul_le_mul_left ht (Nat.two_pow_pos _)

private theorem river_select_age (hh : h+21 ≤ B) (hu : R < 2^18)
    (hc : 2^(B-(h+1)) ≤ A.card)
    (ha : ∀ x ∈ A, ∃ i ≤ R, collatzAccel^[i] x = 1) :
    ∃ S ⊆ A, SameAge S ∧ 2^(B-(h+19)) ≤ S.card := by
  classical
  have hfirst : ∀ x ∈ A, ∃ i < 2^18, collatzAccel^[i] x = 1 ∧
      ∀ j < i, collatzAccel^[j] x ≠ 1 := by
    intro x hx
    obtain ⟨k,hk,he⟩ := ha x hx
    have h : ∃ i, collatzAccel^[i] x = 1 := ⟨k,he⟩
    exact ⟨Nat.find h, ((Nat.find_min' h he).trans hk).trans_lt hu, Nat.find_spec h,
      fun _ hj => Nat.find_min h hj⟩
  choose! age hage using hfirst
  have map : ∀ x ∈ A, age x ∈ range (2^18) := fun x hx => mem_range.mpr (hage x hx).1
  have hcount : (range (2^18)).card * 2^(B-(h+19)) ≤ A.card := by
    rw [card_range, ← pow_add,show 18+(B-(h+19)) = B-(h+1) by omega]
    exact hc
  obtain ⟨i,_,hi⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to map
    ⟨0,mem_range.mpr (by decide)⟩ hcount
  refine ⟨A.filter (fun x => age x = i),filter_subset _ _,⟨i,?_⟩,hi⟩
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rw [← he]
  exact (hage x hx).2

private theorem river_source_mass (hh : h+21 ≤ B) (hc : 2^(B-(h+19)) ≤ A.card)
    (hu : ∀ x ∈ A, 0 < x ∧ x < 2^(B+2)) :
    5 ≤ 6*(2:ℚ)^(h+21)*mass A := by
  have hcard : (2:ℚ)^(B-(h+19)) ≤ A.card := by exact_mod_cast hc
  have hm : (A.card:ℚ) ≤ 2^(B+2)*mass A := by
    rw [mass,mul_sum]
    calc
      _ = ∑ _ ∈ A, (1:ℚ) := by simp
      _ ≤ _ := by
        refine sum_le_sum fun x hx => ?_
        have hp : (0:ℚ) < x := by exact_mod_cast (hu x hx).1
        rw [← mul_div_assoc,mul_one, le_div_iff₀ hp,one_mul]
        exact_mod_cast (hu x hx).2.le
  have h₁ : (1:ℚ) ≤ 2^(h+21)*mass A := by
    rw [show (2:ℚ)^(B+2) = 2^(B-(h+19))*2^(h+21) by
      rw [← pow_add, show B-(h+19)+(h+21) = B+2 by omega], mul_assoc] at hm
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < 2^(B-(h+19)))
    rw [mul_one]
    exact hcard.trans hm
  linarith only [h₁]

theorem river_gather_from (hh : h+21 ≤ B) (hu : R < 2^18) (hm : 3^l ≤ 2^B)
    (hd : Stage.fraction l bad ≤ 1/2^(h+4))
    (hc : 2^(B-h) ≤ A.card)
    (ha : ∀ x ∈ A, 2^(B-2) ≤ x ∧ x < 2^(B+2) ∧ Odd x ∧ x%3 ≠ 0 ∧
      ∃ i ≤ R, collatzAccel^[i] x = 1) :
    ∃ S : Finset ℕ, SameAge S ∧ 5 ≤ 6*(2:ℚ)^(h+21)*mass S ∧
      ∀ x ∈ S, 2^(B-2) ≤ x ∧ x < 2^(B+2) ∧ Odd x ∧ x%3 ≠ 0 ∧
        x%3^l ∉ bad ∧ ∃ i ≤ R, collatzAccel^[i] x = 1 := by
  let kept := A.filter (fun x => x%3^l ∉ bad)
  have hk : 2^(B-(h+1)) ≤ kept.card := by
    have hl : (A.filter (fun x => x%3^l ∈ bad)).card ≤ 2^(B-(h+1)) :=
      river_lost_bound hh hm hd (fun x hx => (ha x (mem_filter.mp hx).1).2.1)
        (fun _ hx => (mem_filter.mp hx).2)
    have hs : (A.filter (fun x => x%3^l ∈ bad)).card + kept.card = A.card :=
      card_filter_add_card_filter_not (fun x => x%3^l ∈ bad)
    have hp : 2^(B-h) = (2:ℕ)*2^(B-(h+1)) := by
      rw [← pow_succ',show B-(h+1)+1=B-h by omega]
    omega
  obtain ⟨S,hs,he,hsize⟩ := river_select_age hh hu hk
    (fun x hx => (ha x (mem_filter.mp hx).1).2.2.2.2)
  refine ⟨S,he,river_source_mass hh hsize ?_,?_⟩
  · intro x hx
    obtain ⟨hl,hh',_⟩ := ha x (mem_filter.mp (hs hx)).1
    exact ⟨(Nat.two_pow_pos _).trans_le hl,hh'⟩
  intro x hx
  obtain ⟨hx',hm'⟩ := mem_filter.mp (hs hx)
  obtain ⟨hl,hh',ho,hunit,hage⟩ := ha x hx'
  exact ⟨hl,hh',ho,hunit,hm',hage⟩

#print axioms river_gather_from
end CollatzLocal.Narrow.DensityRoute.PowerLift
end
