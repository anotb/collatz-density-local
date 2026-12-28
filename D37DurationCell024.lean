module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 472392 473121 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 473121 473850 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 473850 474579 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 474579 475308 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 475308 476037 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 476037 476766 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 476766 477495 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 477495 478224 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 478224 478953 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 478953 479682 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 479682 480411 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 480411 481140 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 481140 481869 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 481869 482598 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 482598 483327 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 483327 484056 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 484056 484785 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 484785 485514 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 485514 486243 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 486243 486972 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 486972 487701 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 487701 488430 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 488430 489159 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 489159 489888 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 489888 490617 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 490617 491346 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 491346 492075 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell24 : Verified table 472392 492075 :=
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
#print axioms cell24
end CollatzLocal.DurCheck
end
