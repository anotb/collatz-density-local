module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 452709 453438 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 453438 454167 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 454167 454896 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 454896 455625 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 455625 456354 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 456354 457083 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 457083 457812 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 457812 458541 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 458541 459270 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 459270 459999 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 459999 460728 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 460728 461457 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 461457 462186 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 462186 462915 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 462915 463644 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 463644 464373 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 464373 465102 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 465102 465831 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 465831 466560 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 466560 467289 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 467289 468018 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 468018 468747 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 468747 469476 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 469476 470205 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 470205 470934 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 470934 471663 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 471663 472392 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell23 : Verified table 452709 472392 :=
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
#print axioms cell23
end CollatzLocal.DurCheck
end
