module
public import D37CarrySquare
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public import Level.Five.GateBatchOrder

/-! Read one prescribed bit from the progression mask, then one bit from
its 32-bit coefficient. -/
@[expose] public section
namespace CollatzLocal.CarryCheck
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def rep (D l : ℕ) := (2^(l*D)-1)/(2^D-1)

theorem rep_geometric {D : ℕ} (hd : 0 < D) (l : ℕ) :
    (2^D-1)*rep D l+1 = 2^(l*D) := by
  have h : 1 < (2:ℕ)^D := Nat.one_lt_two_pow hd.ne'
  have hs : ∃ v, 2^(l*D) = (2^D-1)*v+1 := by
    induction l with
    | zero => exact ⟨0, by simp⟩
    | succ l ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨2^D*v+1,?_⟩
      rw [Nat.succ_mul,pow_add,hv,add_mul,one_mul,mul_add (2^D-1),mul_one,
        ← mul_assoc, mul_right_comm (2^D-1) v, mul_assoc]
      omega
  obtain ⟨v,hv⟩ := hs
  rw [rep,hv,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]

theorem rep_bit {D l t : ℕ} (hd : 0 < D) (ht : t < l) :
    (rep D l).testBit (D*t) = true := by
  have h : 1 < (2:ℕ)^D := Nat.one_lt_two_pow hd.ne'
  induction l generalizing t with
  | zero => omega
  | succ l ih =>
    have hr : rep D (l+1) = 2^D*rep D l + 1 := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2^D-1)
      apply Nat.add_right_cancel (m := 1)
      rw [rep_geometric hd,add_mul,one_mul,pow_add,mul_comm _ (2^D),← rep_geometric hd l]
      rw [mul_add (2^D),mul_one, mul_add _ _ 1, mul_one,
        mul_left_comm (2^D-1) (2^D)]
      omega
    rw [hr,Nat.testBit_two_pow_mul_add _ h]
    cases t with
    | zero => rw [mul_zero,ite_eq_left hd]; decide
    | succ t =>
      rw [Nat.mul_succ,ite_eq_right (by omega),Nat.add_sub_cancel]
      exact ih (by omega)

theorem bit_progression {t l : ℕ} (o b : ℕ) (ht : t < l) :
    (progression o l b).testBit (o+2^b*t) = true := by
  rw [progression]
  simp only [Nat.testBit_shiftLeft,decide_eq_true (Nat.le_add_right ..),Bool.true_and,
    Nat.add_sub_cancel_left]
  simp only [Nat.shiftLeft_eq, one_mul]
  exact rep_bit (by positivity) ht

theorem extend {i S k : ℕ}
    (h : ∃ t < k, (fold S k).testBit (i+t) = true) :
    ∃ t < 2*k, S.testBit (i+t) = true := by
  obtain ⟨t,ht,hb⟩ := h
  rw [fold, Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hb
  rcases hb with h|h
  · exact ⟨t, by omega, h⟩
  exact ⟨k+t,by omega,by rwa [Nat.add_left_comm]⟩

theorem unfurl {i S : ℕ} (h : (broad S).testBit i = true) :
    ∃ t < 32, S.testBit (i+t) = true := by
  have h₁ : ∃ t < 1, (broad S).testBit (i+t) = true := ⟨0,by decide,h⟩
  unfold broad at h₁
  exact extend (extend (extend (extend (extend h₁))))

theorem caught {o l b n A t : ℕ} (h : covered o l b n A = true) (ht : t < l) :
    ∃ k < 32, ((poly 13 n A * 2^(32*(A%Batch.base)))^2).testBit
      (32*(o+2^b*t)+k) = true := by
  simp only [covered,Nat.beq_eq] at h
  have hp := bit_progression (32*o) (b+5) ht
  rw [show 32*o+2^(b+5)*t = 32*(o+2^b*t) by rw [pow_add]; ring] at hp
  have hb := congrArg (fun x : ℕ => x.testBit (32*(o+2^b*t))) h
  simp only [Nat.testBit_and,hp,Bool.and_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
    decide_eq_true_eq] at hb
  obtain ⟨k,hk,he⟩ := unfurl hb.2
  refine ⟨k,hk,?_⟩
  rw [mul_pow, pow_two (poly 13 n A), ← pow_mul, show 32*(A%Batch.base)*2=64*(A%Batch.base) by omega,
    ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and]
  rwa [show 32*(o+2^b*t)+k-64*(A%Batch.base)=32*(o+2^b*t)-64*(A%Batch.base)+k by omega]

#print axioms caught
end CollatzLocal.CarryCheck
end
