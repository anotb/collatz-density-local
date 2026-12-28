module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 354294 355023 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 355023 355752 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 355752 356481 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 356481 357210 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 357210 357939 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 357939 358668 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 358668 359397 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 359397 360126 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 360126 360855 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 360855 361584 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 361584 362313 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 362313 363042 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 363042 363771 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 363771 364500 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 364500 365229 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 365229 365958 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 365958 366687 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 366687 367416 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 367416 368145 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 368145 368874 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 368874 369603 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 369603 370332 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 370332 371061 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 371061 371790 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 371790 372519 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 372519 373248 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 373248 373977 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell18 : Verified table 354294 373977 :=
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
#print axioms cell18
end CollatzLocal.DurCheck
end
