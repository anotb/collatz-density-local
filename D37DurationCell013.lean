module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 255879 256608 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 256608 257337 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 257337 258066 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 258066 258795 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 258795 259524 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 259524 260253 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 260253 260982 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 260982 261711 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 261711 262440 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 262440 263169 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 263169 263898 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 263898 264627 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 264627 265356 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 265356 266085 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 266085 266814 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 266814 267543 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 267543 268272 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 268272 269001 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 269001 269730 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 269730 270459 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 270459 271188 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 271188 271917 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 271917 272646 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 272646 273375 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 273375 274104 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 274104 274833 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 274833 275562 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell13 : Verified table 255879 275562 :=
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
#print axioms cell13
end CollatzLocal.DurCheck
end
