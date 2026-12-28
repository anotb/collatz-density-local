module

/-! The two entries at each residue are a weight and an upper envelope. -/
@[expose] public section
namespace CollatzLocal.DurCheck

def scale : Nat := 9479023212
def modSize : Nat := 531441
def weight (F : Nat → Nat) (i : Nat) := F i % 1099511627776
def envelope (F : Nat → Nat) (i : Nat) := F i / 1099511627776

def row (F : Nat → Nat) (i : Nat) : Bool :=
  let w := weight F i
  let b := envelope F ((4*i+1)%modSize)
  let c := envelope F ((2*i+1)%modSize)
  Nat.ble w (12*scale) &&
  (Nat.beq (i%3) 0 || Nat.ble scale w) &&
  Nat.ble (10000*w + 4761*b) (10000*envelope F i) &&
  Nat.ble (4761*(b+11)) (7522*weight F ((3*i+1)%modSize)) &&
  Nat.ble (6900*(c+11)) (7522*weight F ((3*i+2)%modSize))

def test (F : Nat → Nat) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => row F (a+n) && test F a n

inductive Verified (F : Nat → Nat) : Nat → Nat → Prop
  | piece {a n} (h : test F a n = true) : Verified F a (a+n)
  | add {a b c} (left : Verified F a b) (right : Verified F b c) : Verified F a c

#print axioms Verified.add
end CollatzLocal.DurCheck
end
