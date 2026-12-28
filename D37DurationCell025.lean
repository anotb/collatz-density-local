module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 492075 492804 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 492804 493533 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 493533 494262 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 494262 494991 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 494991 495720 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 495720 496449 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 496449 497178 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 497178 497907 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 497907 498636 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 498636 499365 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 499365 500094 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 500094 500823 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 500823 501552 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 501552 502281 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 502281 503010 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 503010 503739 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 503739 504468 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 504468 505197 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 505197 505926 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 505926 506655 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 506655 507384 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 507384 508113 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 508113 508842 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 508842 509571 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 509571 510300 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 510300 511029 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 511029 511758 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell25 : Verified table 492075 511758 :=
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
#print axioms cell25
end CollatzLocal.DurCheck
end
