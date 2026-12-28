module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 157464 158193 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 158193 158922 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 158922 159651 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 159651 160380 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 160380 161109 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 161109 161838 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 161838 162567 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 162567 163296 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 163296 164025 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 164025 164754 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 164754 165483 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 165483 166212 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 166212 166941 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 166941 167670 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 167670 168399 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 168399 169128 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 169128 169857 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 169857 170586 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 170586 171315 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 171315 172044 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 172044 172773 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 172773 173502 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 173502 174231 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 174231 174960 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 174960 175689 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 175689 176418 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 176418 177147 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell8 : Verified table 157464 177147 :=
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
#print axioms cell8
end CollatzLocal.DurCheck
end
