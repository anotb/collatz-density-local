module
public import D37DeltaBloomSeries

@[expose] public section
namespace CollatzLocal.Narrow.DensityRoute.Port.Snow
open Orchard
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option exponentiation.threshold 500000

def w0 (i : Nat) := (0x2000002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00b002c00a >>> (14*i)) % 16384
def w1 (i : Nat) := (0x20000048012004801200480120048012004801200480120048011003800c002c007 >>> (14*i)) % 16384
def w2 (i : Nat) := (0x2000008c023008c023008c023008c023008c023008c01e005800d001c0050010004 >>> (14*i)) % 16384
def w3 (i : Nat) := (0x20005780efb28ec76c1318343081810a022004d00c000e001c0050010003000c003 >>> (14*i)) % 16384

def combine (s t : Sprout.Book) : Sprout.Book where
  f := fun j => if j < s.initial+s.size then s.f j else t.f (j-(s.initial+s.size))
  ref := s.ref
  shapes := s.shapes
  nt := s.nt
  initial := s.initial+s.size+(t.initial+t.size)
  size := 0

def stack (s : Nat → Sprout.Book) (i : Nat) := combine (s i) (series.short i)
def test (a : Family) (j : Nat) :=
  let z := a.point j
  decide (Lite.K (a.long.f j) = Lite.K z ∧ Lite.B (a.long.f j) = Lite.B z ∧ Lite.D (a.long.f j) = Lite.D z) &&
  Prior.scan (Premium.need a.inputs z) 0 18 &&
  (Ladder.invoice w0 18 z && Ladder.invoice w1 18 z && Ladder.invoice w2 18 z && Ladder.invoice w3 18 z)

#print axioms combine
end CollatzLocal.Narrow.DensityRoute.Port.Snow
end
