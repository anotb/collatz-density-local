module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 275562 276291 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 276291 277020 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 277020 277749 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 277749 278478 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 278478 279207 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 279207 279936 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 279936 280665 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 280665 281394 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 281394 282123 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 282123 282852 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 282852 283581 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 283581 284310 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 284310 285039 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 285039 285768 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 285768 286497 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 286497 287226 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 287226 287955 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 287955 288684 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 288684 289413 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 289413 290142 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 290142 290871 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 290871 291600 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 291600 292329 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 292329 293058 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 293058 293787 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 293787 294516 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 294516 295245 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell14 : Verified table 275562 295245 :=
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
#print axioms cell14
end CollatzLocal.DurCheck
end
