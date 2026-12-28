module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 433026 433755 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 433755 434484 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 434484 435213 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 435213 435942 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 435942 436671 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 436671 437400 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 437400 438129 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 438129 438858 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 438858 439587 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 439587 440316 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 440316 441045 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 441045 441774 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 441774 442503 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 442503 443232 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 443232 443961 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 443961 444690 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 444690 445419 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 445419 446148 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 446148 446877 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 446877 447606 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 447606 448335 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 448335 449064 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 449064 449793 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 449793 450522 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 450522 451251 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 451251 451980 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 451980 452709 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell22 : Verified table 433026 452709 :=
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
#print axioms cell22
end CollatzLocal.DurCheck
end
