module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 59049 59778 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 59778 60507 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 60507 61236 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 61236 61965 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 61965 62694 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 62694 63423 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 63423 64152 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 64152 64881 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 64881 65610 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 65610 66339 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 66339 67068 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 67068 67797 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 67797 68526 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 68526 69255 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 69255 69984 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 69984 70713 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 70713 71442 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 71442 72171 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 72171 72900 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 72900 73629 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 73629 74358 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 74358 75087 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 75087 75816 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 75816 76545 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 76545 77274 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 77274 78003 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 78003 78732 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell3 : Verified table 59049 78732 :=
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
#print axioms cell3
end CollatzLocal.DurCheck
end
