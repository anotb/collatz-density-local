module
public import D37DeltaBloomEight
public import Level.Five.GateNarrowReceiverCheckSound

/-! The shorter expression used on every packet reads exactly the same
zero runs as the general interpreter. -/
@[expose] public section
namespace CollatzLocal.Fold.Header.Receiver.South
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem mask (z : Nat) (i : Nat) :
    Nat.land z (Nat.sub (Nat.shiftLeft 1 i) 1) = z % 2^i := by
  change z &&& ((1 <<< i) - 1) = _
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

theorem trim (z r : Nat) : gaps 9 r (z%2^(9*r)) = gaps 9 r z := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    have split : 2^(9*(r+1)) = (2:Nat)^9*2^(9*r) := by
      rw [Nat.mul_succ, Nat.add_comm, pow_add]
    have crop : Nat.shiftRight (z%2^(9*(r+1))) 9 = Nat.shiftRight z 9 % 2^(9*r) := by
      change (z%2^(9*(r+1))) >>> 9 = (z >>> 9) % 2^(9*r)
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,split,Nat.mod_mul_right_div_self]
    have hv : z % 2^(9*(r+1)) % 2^9 = z % 2^9 := by
      rw [split,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
    simp only [gaps,crop,ih,mask,hv]

theorem read (z : Nat) : value (Nat.land z 4722366482869645213695) = gaps 9 8 z := by
  have h : Nat.land z 4722366482869645213695 = z%2^(9*8) := mask z 72
  rw [h,←trim z 8]
  have shift (x n : Nat) : Nat.shiftRight x n = x / 2^n := Nat.shiftRight_eq_div_pow x n
  simp only [value,gaps,shift,Nat.div_div_eq_div_mul]
  rfl

theorem same (b n x z : Nat) : check b n x z = scan 9 8 b (3^30) (3^16) n x z := by
  induction n generalizing x z with
  | zero => rfl
  | succ n ih => rw [check,scan,read,ih]; rfl

theorem covered {D p n : Nat} (t : Range D p n) : Covered D 8 16 14 p n := by
  induction t with
  | chunk z h =>
    rw [same] at h
    exact Covered.chunk 9 z h
  | join _ _ x y => exact Covered.join x y

#print axioms read
#print axioms covered
end CollatzLocal.Fold.Header.Receiver.South
end
