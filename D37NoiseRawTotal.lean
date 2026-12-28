module
public import D37NoiseRaw

/-! Reading one payment in a full list. -/
@[expose] public section
namespace CollatzLocal.NoiseRaw

def recordAt (packet : List Row) (i : Nat) := packet[i]?.getD ⟨0,0,0,0⟩

def spent (packet : List Row) : Nat → Nat
  | 0 => 0
  | i+1 => spent packet i + (recordAt packet i).cap

theorem member {n : Nat} {packet : List Row} (hp : All n packet)
    (i : Nat) (hi : i < packet.length) : Paid n (recordAt packet i) := by
  induction packet generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons x xs ih =>
    rw [All] at hp
    cases i with
    | zero => exact hp.1
    | succ i => exact ih hp.2 i (Nat.lt_of_succ_lt_succ hi)

#print axioms member
end CollatzLocal.NoiseRaw
end
