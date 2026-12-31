module
public import PriceAdvance

/-! A price for the exact shifted-height ratio on side branches. -/
@[expose] public section
namespace CollatzLocal.Narrow.RangePlus.Close

variable {m n : Nat}

def quote (t y : Nat) := t + 9*t / (10*(3*y+1))

def bill (p : Prices m n) (w : Nat → Nat → Nat) (c y : Nat) :=
  p.a * w (min 13 (c+2)) (4*y+1) +
    if c = 0 then 0
    else if y%3 = 1 then quote p.b y * w c ((4*y-1)/3)
    else if y%3 = 2 then quote p.d y * w (c-1) ((2*y-1)/3)
    else 0

def raisePrice (p : Prices m n) (w : Nat → Nat → Nat) (c y : Nat) :=
  min 134217727 (bill p w c y / 268435456)

def pricesAfter (p : Prices m n) (w : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0 => w
  | d+1 => raisePrice p (pricesAfter p w d)

#print axioms quote
#print axioms pricesAfter
end CollatzLocal.Narrow.RangePlus.Close
end
