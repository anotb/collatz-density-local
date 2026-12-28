module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 314928 315657 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 315657 316386 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 316386 317115 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 317115 317844 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 317844 318573 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 318573 319302 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 319302 320031 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 320031 320760 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 320760 321489 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 321489 322218 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 322218 322947 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 322947 323676 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 323676 324405 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 324405 325134 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 325134 325863 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 325863 326592 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 326592 327321 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 327321 328050 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 328050 328779 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 328779 329508 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 329508 330237 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 330237 330966 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 330966 331695 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 331695 332424 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 332424 333153 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 333153 333882 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 333882 334611 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell16 : Verified table 314928 334611 :=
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
#print axioms cell16
end CollatzLocal.DurCheck
end
