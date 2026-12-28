module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 78732 79461 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 79461 80190 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 80190 80919 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 80919 81648 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 81648 82377 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 82377 83106 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 83106 83835 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 83835 84564 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 84564 85293 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 85293 86022 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 86022 86751 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 86751 87480 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 87480 88209 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 88209 88938 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 88938 89667 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 89667 90396 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 90396 91125 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 91125 91854 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 91854 92583 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 92583 93312 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 93312 94041 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 94041 94770 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 94770 95499 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 95499 96228 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 96228 96957 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 96957 97686 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 97686 98415 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell4 : Verified table 78732 98415 :=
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
#print axioms cell4
end CollatzLocal.DurCheck
end
