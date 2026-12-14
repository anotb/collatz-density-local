module

public import Level.Count.Comparison.CompactLane

/-!
# Sharing a table of lifts between two header widths

For each quotient modulo 3^12, check its three lifts modulo 3^13. A
separate comparison ensures that in at least one of the three witnesses
the highest occupied position is below 685.
-/

@[expose] public section
namespace CollatzLocal.Narrow.Compact.Lane
open CollatzLocal.Batch

def first (n z : Nat) : Nat := z &&& (4095 * repeatOnes n)

def late (n z : Nat) : Nat := above n (first n z) 685

def triple (s n a b c : Nat) : Bool :=
  check 950 5 11 s n a &&
  check 950 5 11 (3 ^ 12 + s) n b &&
  check 950 5 11 (2 * 3 ^ 12 + s) n c &&
  decide (late n a &&& late n b &&& late n c = 0)

inductive Joint : Nat → Nat → Prop
  | packet {s n : Nat} (a b c : Nat) (h : triple s n a b c = true) : Joint s n
  | join {s n m : Nat} (l : Joint s n) (u : Joint (s+n) m) : Joint s (n+m)

end CollatzLocal.Narrow.Compact.Lane
end
