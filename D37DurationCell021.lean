module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 413343 414072 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 414072 414801 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 414801 415530 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 415530 416259 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 416259 416988 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 416988 417717 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 417717 418446 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 418446 419175 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 419175 419904 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 419904 420633 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 420633 421362 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 421362 422091 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 422091 422820 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 422820 423549 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 423549 424278 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 424278 425007 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 425007 425736 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 425736 426465 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 426465 427194 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 427194 427923 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 427923 428652 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 428652 429381 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 429381 430110 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 430110 430839 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 430839 431568 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 431568 432297 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 432297 433026 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell21 : Verified table 413343 433026 :=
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
#print axioms cell21
end CollatzLocal.DurCheck
end
