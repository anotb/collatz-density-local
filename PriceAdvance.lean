module
public import PlusRows

/-!
# Short exact branches before paying the projected table price

The immutable lower envelopes can be read at the true integer
arguments of the last layer. A few initial inverse steps then retain
the trits that a direct projection would discard.
-/

@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Improve
open CollatzLocal.Batch

variable {m n : Nat}

def field (n r : Nat) (s : Nat → Nat) (z : Nat) :=
  ((s (z%r) >>> (64*(z/r%n))) % base) &&& 134217727

def due (p : Prices m n) (w : Nat → Nat → Nat) (c y : Nat) :=
  p.a * w (min 13 (c+2)) (4*y+1) +
    if c = 0 then 0
    else if y%3 = 1 then p.b * w c ((4*y-1)/3)
    else if y%3 = 2 then p.d * w (c-1) ((2*y-1)/3)
    else 0

def advance (p : Prices m n) (w : Nat → Nat → Nat) (c y : Nat) :=
  min 134217727 (due p w c y / 268435456)

def turns (p : Prices m n) (w : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0 => w
  | d+1 => advance p (turns p w d)

#print axioms field
#print axioms turns
end CollatzLocal.Narrow.RangePlus.Improve
end
