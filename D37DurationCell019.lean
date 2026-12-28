module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 373977 374706 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 374706 375435 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 375435 376164 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 376164 376893 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 376893 377622 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 377622 378351 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 378351 379080 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 379080 379809 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 379809 380538 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 380538 381267 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 381267 381996 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 381996 382725 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 382725 383454 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 383454 384183 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 384183 384912 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 384912 385641 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 385641 386370 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 386370 387099 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 387099 387828 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 387828 388557 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 388557 389286 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 389286 390015 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 390015 390744 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 390744 391473 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 391473 392202 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 392202 392931 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 392931 393660 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell19 : Verified table 373977 393660 :=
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
#print axioms cell19
end CollatzLocal.DurCheck
end
