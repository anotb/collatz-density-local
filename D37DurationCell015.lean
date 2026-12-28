module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 295245 295974 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 295974 296703 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 296703 297432 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 297432 298161 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 298161 298890 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 298890 299619 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 299619 300348 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 300348 301077 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 301077 301806 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 301806 302535 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 302535 303264 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 303264 303993 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 303993 304722 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 304722 305451 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 305451 306180 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 306180 306909 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 306909 307638 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 307638 308367 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 308367 309096 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 309096 309825 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 309825 310554 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 310554 311283 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 311283 312012 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 312012 312741 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 312741 313470 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 313470 314199 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 314199 314928 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell15 : Verified table 295245 314928 :=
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
#print axioms cell15
end CollatzLocal.DurCheck
end
