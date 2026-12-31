module

public meta import Lean

/-! Fast aligned packet reader. Only complete 64-bit words are admitted. -/
namespace CollatzLocal.Narrow.RangePlus.Wide

private meta def word (b : ByteArray) (s : Nat) : UInt64 :=
  b[s]!.toUInt64 ||| (b[s+1]!.toUInt64 <<< 8) |||
  (b[s+2]!.toUInt64 <<< 16) ||| (b[s+3]!.toUInt64 <<< 24) |||
  (b[s+4]!.toUInt64 <<< 32) ||| (b[s+5]!.toUInt64 <<< 40) |||
  (b[s+6]!.toUInt64 <<< 48) ||| (b[s+7]!.toUInt64 <<< 56)

public meta partial def words (b : ByteArray) (s n : Nat) : Nat :=
  if n ≤ 1 then (word b s).toNat
  else
    let m := n/2
    words b s m + (words b (s+8*m) (n-m) <<< (64*m))

public def lanes : Nat := 64
#print axioms lanes
end CollatzLocal.Narrow.RangePlus.Wide
