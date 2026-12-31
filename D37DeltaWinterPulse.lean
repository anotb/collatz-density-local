module
public import D37DeltaWinterFloorLaw
public import D37DeltaWinterIce
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A weight on shortcut parities. Each full period has exactly
the binomial mass, including the residue 0. -/
@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Pulse
open Finset CollatzPosDens CollatzPosDens.Level.FixedTime LowProof
open _root_.CollatzLocal.WinterFloor (first_mark)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem mark_shift (s x k : ℕ) : J (x + 2^s*k) s = J x s := by
  induction s generalizing x k with
  | zero => simp [J]
  | succ s ih =>
    rw [first_mark,first_mark x, pow_succ',Nat.mul_assoc]
    have he : (x+2*(2^s*k))%2 = x%2 := by omega
    simp only [he,tmap]
    split
    · rw [show (x+2*(2^s*k))/2 = x/2+2^s*k by omega,ih]
    · rw [show (3*(x+2*(2^s*k))+1)/2 = (3*x+1)/2 + 2^s*(3*k) by
            rw [show 2^s*(3*k)=3*(2^s*k) by ring]; omega,ih]

theorem mark_mod (s x : ℕ) : J (x % 2^s) s = J x s := by
  have h := mark_shift s (x%2^s) (x/2^s)
  rw [Nat.mod_add_div] at h
  exact h.symm

def weight (a b s x : ℕ) := a^(J x s)*b^(s-J x s)

theorem even (a b s u : ℕ) : weight a b (s+1) (2*u) = b * weight a b s u := by
  have he : (2*u)%2 = 0 := by omega
  rw [weight,first_mark,he,tmap,ite_eq_left he,show 2*u/2=u by omega,zero_add,
    show s+1-J u s=s-J u s+1 by have := J_le u s;omega,pow_succ b,weight]
  ring

theorem odd (a b s u : ℕ) :
    weight a b (s+1) (2*u+1) = a * weight a b s ((3*u+2)%2^s) := by
  have he : (2*u+1)%2 = 1 := by omega
  rw [weight,first_mark,he,tmap,ite_eq_right (by omega),show (3*(2*u+1)+1)/2=3*u+2 by omega,
    Nat.add_comm 1,Nat.add_sub_add_right,pow_succ a,weight,mark_mod]
  ring

theorem twice (f : ℕ → ℕ) (n : ℕ) :
    (∑ x ∈ range (2*n), f x) = ∑ u ∈ range n, (f (2*u)+f (2*u+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,Nat.add_assoc]

theorem permute (f : ℕ → ℕ) (s : ℕ) :
    (∑ u ∈ range (2^s), f ((3*u+2)%2^s)) = ∑ u ∈ range (2^s), f u := by
  let p := fun u => (3*u+2)%2^s
  have inj : Set.InjOn p (range (2^s)) := by
    intro u hu v hv h
    have he : 3*u ≡ 3*v [MOD 2^s] := Nat.ModEq.add_right_cancel' 2 h
    exact (Nat.ModEq.cancel_left_of_coprime ((show Nat.Coprime 2 3 by decide).pow_left s)
      he).eq_of_lt_of_lt (mem_range.mp hu) (mem_range.mp hv)
  have eq : (range (2^s)).image p = range (2^s) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨v,_,rfl⟩ := mem_image.mp hu
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    · rw [card_image_of_injOn inj]
  exact (sum_image inj (f:=f)).symm.trans (congrArg (fun S => ∑ x ∈ S, f x) eq)

theorem total (a b s : ℕ) :
    (∑ x ∈ range (2^s), weight a b s x) = (a+b)^s := by
  induction s with
  | zero => simp [weight,J]
  | succ s ih =>
    rw [pow_succ' 2,twice]
    simp only [even,odd,sum_add_distrib,← mul_sum]
    rw [permute (weight a b s) s,ih,pow_succ (a+b)]
    ring

def rich (h s : ℕ) := (range (2^s)).filter fun x => h ≤ J x s

theorem sparsity {a b h s k : ℕ} (hb : 0<b) (ha : b≤a)
    (ht : (a+b)^s*2^k ≤ 2^s*(a^h*b^(s-h))) :
    (rich h s).card*2^k ≤ 2^s := by
  have hp := hb.trans_le ha
  have h₁ : (rich h s).card*(a^h*b^(s-h)) ≤ (a+b)^s := by
    rw [← total,← smul_eq_mul,← sum_const]
    refine le_trans (b:=∑ x ∈ rich h s, weight a b s x) (sum_le_sum ?_)
      (sum_le_sum_of_subset (filter_subset _ _))
    intro x hx
    have hj := (mem_filter.mp hx).2
    have hl := J_le x s
    rw [weight,show s-h=J x s-h+(s-J x s) by omega,pow_add,← mul_assoc]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)).trans ?_
    rw [← pow_add, Nat.add_sub_of_le hj]
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < a^h*b^(s-h))
  rw [Nat.mul_right_comm]
  exact (Nat.mul_le_mul_right _ h₁).trans ht

#print axioms total
#print axioms sparsity
end CollatzLocal.Narrow.DensityRoute.Port.Source.Contact.Pulse
end
