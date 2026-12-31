module
public import D37DeltaWinterFloorBase
public import D37ShortAge
import Mathlib.Tactic.Ring

/-! A single residue represents a whole arithmetic progression. After a
shortcut, splitting its index according to parity gives the two smaller
progressions used by scan. -/
@[expose] public section
namespace CollatzLocal.WinterFloor
open CollatzPosDens CollatzPosDens.Level.FixedTime
open Narrow.DensityRoute.Port.Source.LowProof
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def Clears (d t x : Nat) : Prop := ∃ i ≤ t, d + 5*J x i ≤ 3*i

theorem zero (t x : Nat) : Clears 0 t x :=
  ⟨0,Nat.zero_le _,by simp [J]⟩

theorem first_mark (x i : Nat) : J x (i+1) = x%2 + J (tmap x) i := by
  induction i with
  | zero => simp [J]
  | succ i ih =>
    rw [J_succ x,ih,J_succ (tmap x), Function.iterate_succ_apply, Nat.add_assoc]

theorem lift {x d t : Nat}
    (h : Clears (d+5*(x%2)-3) t (tmap x)) : Clears d (t+1) x := by
  obtain ⟨i,hi,hj⟩ := h
  refine ⟨i+1,by omega,?_⟩
  rw [first_mark]
  omega

theorem tail_sound {n z d : Nat} (h : tail n d z = true) : Clears d n z := by
  induction n generalizing z d with
  | zero =>
    simp only [tail,beq_iff_eq] at h
    subst d; exact zero _ _
  | succ n ih =>
    by_cases hd : d = 0
    · subst d; exact zero _ _
    apply lift
    rw [tail,ite_eq_right hd] at h
    rcases Nat.mod_two_eq_zero_or_one z with hz | hz
    · rw [ite_eq_left hz] at h
      rw [hz,tmap,ite_eq_left hz]
      exact ih h
    · have h₀ : z%2 ≠ 0 := by omega
      rw [ite_eq_right h₀] at h
      rw [hz,tmap,ite_eq_right h₀,show d+5*1-3=d+2 by omega]
      exact ih h

private theorem even_step {a z n d q r : Nat} (hz : z%2=0)
    (hc : ∀ u < 2^n, Clears (d-3) (r+n) (z/2 + a*u)) (hq : q < 2^n) :
    Clears (d+5*((z+a*(2*q))%2)-3) (r+n) (tmap (z+a*(2*q))) := by
  rw [show z+a*(2*q)=z+2*(a*q) by ring]
  have he : (z+2*(a*q))%2=0 := by omega
  rw [he,tmap,ite_eq_left he,show (z+2*(a*q))/2=z/2+a*q by omega]
  exact hc q hq

private theorem odd_step {a z n d q r : Nat} (hz : z%2=1)
    (hc : ∀ u < 2^n, Clears (d+2) (r+n) ((3*z+1)/2 + (3*a)*u)) (hq : q < 2^n) :
    Clears (d+5*((z+a*(2*q))%2)-3) (r+n) (tmap (z+a*(2*q))) := by
  rw [show z+a*(2*q)=z+2*(a*q) by ring]
  have he : (z+2*(a*q))%2=1 := by omega
  rw [he,tmap,ite_eq_right (by omega : (z+2*(a*q))%2≠0),show d+5*1-3=d+2 by omega]
  rw [show (3*(z+2*(a*q))+1)/2 = (3*z+1)/2+(3*a)*q by
      rw [Nat.mul_assoc 3 a q]; omega]
  exact hc q hq

theorem scan_sound {r n d a z : Nat} (h : scan r n d a z = true) (ha : Odd a) :
    ∀ u < 2^n, Clears d (r+n) (z+a*u) := by
  induction n generalizing a z d with
  | zero =>
    intro u hu
    rw [pow_zero] at hu
    rw [show u=0 by omega,mul_zero,add_zero]
    exact tail_sound (by simpa only [scan,add_zero] using h)
  | succ n ih =>
    intro u hu
    by_cases hd : d=0
    · subst d; exact zero _ _
    have ha' := Nat.odd_iff.mp ha
    have ha3 : Odd (3*a) := Nat.odd_iff.mpr (by omega)
    rw [scan,ite_eq_right hd] at h
    rw [pow_succ] at hu
    have hq : u/2 < 2^n := by omega
    rw [← Nat.add_assoc]
    apply lift
    rcases Nat.mod_two_eq_zero_or_one z with hz|hz
    · rw [ite_eq_left hz,Bool.and_eq_true] at h
      rcases Nat.mod_two_eq_zero_or_one u with he|he
      · have heq : z+a*u = z+a*(2*(u/2)) := by rw [show 2*(u/2)=u by omega]
        rw [heq]
        exact even_step hz (ih h.1 ha) hq
      · have heq : z+a*u = z+a+a*(2*(u/2)) := by
          rw [show 2*(u/2)=u-1 by omega]
          rw [show z+a+a*(u-1)=z+a*(1+(u-1)) by ring,show 1+(u-1)=u by omega]
        rw [heq]
        exact odd_step (by omega : (z+a)%2=1) (ih h.2 ha3) hq
    · rw [ite_eq_right (by omega : z%2≠0),Bool.and_eq_true] at h
      rcases Nat.mod_two_eq_zero_or_one u with he|he
      · have heq : z+a*u = z+a*(2*(u/2)) := by rw [show 2*(u/2)=u by omega]
        rw [heq]
        exact odd_step hz (ih h.2 ha3) hq
      · have heq : z+a*u = z+a+a*(2*(u/2)) := by
          rw [show 2*(u/2)=u-1 by omega]
          rw [show z+a+a*(u-1)=z+a*(1+(u-1)) by ring,show 1+(u-1)=u by omega]
        rw [heq]
        exact even_step (by omega : (z+a)%2=0) (ih h.1 ha) hq

theorem block {n r y : Nat} (cert : scan r n 2 3 2 = true) (hy : y < 2^(n+1)) :
    ∃ t : ℕ, 0 < t ∧ t ≤ r+n+1 ∧ 5*J y t ≤ 3*t := by
  rw [pow_succ] at hy
  rcases Nat.mod_two_eq_zero_or_one y with he|ho
  · exact ⟨1,by decide,by omega,by simp [J,he]⟩
  have hx : tmap y = 2+3*(y/2) := by rw [tmap,ite_eq_right (by omega : y%2≠0)]; omega
  obtain ⟨i,hi,hj⟩ := scan_sound cert (by decide) (y/2) (by omega)
  refine ⟨i+1,by omega,by omega,?_⟩
  rw [first_mark,ho,hx]
  omega

#print axioms scan_sound
#print axioms block
end CollatzLocal.WinterFloor
end
