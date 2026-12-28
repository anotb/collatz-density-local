module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 118098 118827 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 118827 119556 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 119556 120285 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 120285 121014 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 121014 121743 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 121743 122472 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 122472 123201 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 123201 123930 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 123930 124659 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 124659 125388 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 125388 126117 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 126117 126846 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 126846 127575 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 127575 128304 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 128304 129033 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 129033 129762 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 129762 130491 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 130491 131220 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 131220 131949 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 131949 132678 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 132678 133407 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 133407 134136 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 134136 134865 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 134865 135594 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 135594 136323 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 136323 137052 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 137052 137781 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell6 : Verified table 118098 137781 :=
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
#print axioms cell6
end CollatzLocal.DurCheck
end
