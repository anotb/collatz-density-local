module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 98415 99144 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 99144 99873 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 99873 100602 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 100602 101331 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 101331 102060 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 102060 102789 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 102789 103518 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 103518 104247 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 104247 104976 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 104976 105705 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 105705 106434 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 106434 107163 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 107163 107892 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 107892 108621 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 108621 109350 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 109350 110079 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 110079 110808 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 110808 111537 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 111537 112266 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 112266 112995 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 112995 113724 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 113724 114453 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 114453 115182 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 115182 115911 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 115911 116640 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 116640 117369 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 117369 118098 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell5 : Verified table 98415 118098 :=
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
#print axioms cell5
end CollatzLocal.DurCheck
end
