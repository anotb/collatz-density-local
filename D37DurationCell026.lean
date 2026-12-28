module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 511758 512487 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 512487 513216 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 513216 513945 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 513945 514674 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 514674 515403 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 515403 516132 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 516132 516861 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 516861 517590 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 517590 518319 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 518319 519048 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 519048 519777 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 519777 520506 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 520506 521235 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 521235 521964 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 521964 522693 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 522693 523422 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 523422 524151 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 524151 524880 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 524880 525609 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 525609 526338 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 526338 527067 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 527067 527796 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 527796 528525 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 528525 529254 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 529254 529983 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 529983 530712 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 530712 531441 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell26 : Verified table 511758 531441 :=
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
#print axioms cell26
end CollatzLocal.DurCheck
end
