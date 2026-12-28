module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 19683 20412 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 20412 21141 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 21141 21870 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 21870 22599 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 22599 23328 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 23328 24057 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 24057 24786 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 24786 25515 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 25515 26244 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 26244 26973 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 26973 27702 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 27702 28431 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 28431 29160 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 29160 29889 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 29889 30618 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 30618 31347 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 31347 32076 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 32076 32805 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 32805 33534 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 33534 34263 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 34263 34992 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 34992 35721 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 35721 36450 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 36450 37179 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 37179 37908 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 37908 38637 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 38637 39366 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell1 : Verified table 19683 39366 :=
  (Verified.add (Verified.add (Verified.add (Verified.add u0
  (Verified.add u1
  u2))
  (Verified.add u3
  (Verified.add u4
  u5)))
  (Verified.add (Verified.add u6
  (Verified.add u7
  u8))
  (Verified.add (Verified.add u9
  u10)
  (Verified.add u11
  u12))))
  (Verified.add (Verified.add (Verified.add u13
  (Verified.add u14
  u15))
  (Verified.add (Verified.add u16
  u17)
  (Verified.add u18
  u19)))
  (Verified.add (Verified.add u20
  (Verified.add u21
  u22))
  (Verified.add (Verified.add u23
  u24)
  (Verified.add u25
  u26)))))
#print axioms cell1
end CollatzLocal.DurCheck
end
