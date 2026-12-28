module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 177147 177876 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 177876 178605 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 178605 179334 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 179334 180063 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 180063 180792 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 180792 181521 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 181521 182250 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 182250 182979 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 182979 183708 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 183708 184437 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 184437 185166 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 185166 185895 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 185895 186624 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 186624 187353 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 187353 188082 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 188082 188811 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 188811 189540 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 189540 190269 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 190269 190998 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 190998 191727 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 191727 192456 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 192456 193185 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 193185 193914 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 193914 194643 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 194643 195372 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 195372 196101 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 196101 196830 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell9 : Verified table 177147 196830 :=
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
#print axioms cell9
end CollatzLocal.DurCheck
end
