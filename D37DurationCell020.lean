module
public import D37DurationData

@[expose] public section
namespace CollatzLocal.DurCheck
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem u0 : Verified table 393660 394389 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u1 : Verified table 394389 395118 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u2 : Verified table 395118 395847 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u3 : Verified table 395847 396576 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u4 : Verified table 396576 397305 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u5 : Verified table 397305 398034 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u6 : Verified table 398034 398763 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u7 : Verified table 398763 399492 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u8 : Verified table 399492 400221 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u9 : Verified table 400221 400950 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u10 : Verified table 400950 401679 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u11 : Verified table 401679 402408 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u12 : Verified table 402408 403137 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u13 : Verified table 403137 403866 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u14 : Verified table 403866 404595 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u15 : Verified table 404595 405324 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u16 : Verified table 405324 406053 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u17 : Verified table 406053 406782 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u18 : Verified table 406782 407511 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u19 : Verified table 407511 408240 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u20 : Verified table 408240 408969 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u21 : Verified table 408969 409698 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u22 : Verified table 409698 410427 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u23 : Verified table 410427 411156 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u24 : Verified table 411156 411885 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u25 : Verified table 411885 412614 :=
  Verified.piece (n := 729) (by decide +kernel)
private theorem u26 : Verified table 412614 413343 :=
  Verified.piece (n := 729) (by decide +kernel)
theorem cell20 : Verified table 393660 413343 :=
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
#print axioms cell20
end CollatzLocal.DurCheck
end
