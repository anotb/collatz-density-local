module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 236196 236925 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 236925 237654 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 237654 238383 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 238383 239112 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 239112 239841 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 239841 240570 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 240570 241299 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 241299 242028 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 242028 242757 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 242757 243486 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 243486 244215 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 244215 244944 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 244944 245673 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 245673 246402 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 246402 247131 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 247131 247860 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 247860 248589 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 248589 249318 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 249318 250047 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 250047 250776 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 250776 251505 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 251505 252234 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 252234 252963 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 252963 253692 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 253692 254421 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 254421 255150 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 255150 255879 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell12 : Verified table 236196 255879 :=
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
#print axioms cell12
end CollatzLocal.DurCheck
end
