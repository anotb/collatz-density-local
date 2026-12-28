module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 0 729 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 729 1458 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 1458 2187 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 2187 2916 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 2916 3645 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 3645 4374 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 4374 5103 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 5103 5832 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 5832 6561 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 6561 7290 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 7290 8019 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 8019 8748 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 8748 9477 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 9477 10206 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 10206 10935 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 10935 11664 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 11664 12393 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 12393 13122 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 13122 13851 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 13851 14580 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 14580 15309 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 15309 16038 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 16038 16767 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 16767 17496 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 17496 18225 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 18225 18954 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 18954 19683 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell0 : Verified table 0 19683 :=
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
#print axioms cell0
end CollatzLocal.DurCheck
end
