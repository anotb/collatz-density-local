module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 39366 40095 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 40095 40824 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 40824 41553 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 41553 42282 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 42282 43011 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 43011 43740 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 43740 44469 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 44469 45198 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 45198 45927 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 45927 46656 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 46656 47385 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 47385 48114 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 48114 48843 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 48843 49572 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 49572 50301 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 50301 51030 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 51030 51759 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 51759 52488 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 52488 53217 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 53217 53946 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 53946 54675 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 54675 55404 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 55404 56133 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 56133 56862 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 56862 57591 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 57591 58320 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 58320 59049 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell2 : Verified table 39366 59049 :=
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
#print axioms cell2
end CollatzLocal.DurCheck
end
